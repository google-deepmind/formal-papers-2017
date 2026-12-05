module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan Dreier, Philipp Kuinke, Ba Le Xuan,
   Peter Rossmanith, "Local Structure Theorems for Erdos Renyi Graphs and their Algorithmic
   Applications", arXiv:1709.09152v1, https://arxiv.org/abs/1709.09152v1. Original paper copyright
   (c) 2017 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1709_09152.Defs
public import Mathlib.MeasureTheory.Measure.Real

import Papers.arxiv_1709_09152.FiniteBernoulli
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Order.Interval.Finset.Nat

/-!
# Bounded Expansion of Sparse Erdős–Rényi Graphs (`arXiv:1709.09152`, Section 3.1)

Formalizes Section 3.1 (`main.tex:317-408`) of Jan Dreier, Philipp Kuinke, Ba Le Xuan, and
Peter Rossmanith, "Local Structure Theorems for Erdős–Rényi Graphs and their Algorithmic
Application" (`arXiv:1709.09152`):

1. **Lemma 1 (`\label{lem:pathr}`, `main.tex:327-349`)**: for distinct vertices `u ≠ v`,
   `d ≥ 2`, `d ≤ n`, `1 ≤ r`, the probability `p_r` of a path of length at most `r` between
   `u` and `v` in `G(n, d/n)` satisfies `d / n ≤ p_r ≤ 2 * d ^ r / n`.
2. **Theorem 1 (`\label{thm:bounded_exp}`, `main.tex:355-408`)**: quantitative tail bounds
   `max (n ^ (-(2 * k))) (2 ^ (-n ^ (2/3)))` on the existence of an $r$-shallow topological
   minor of size `k` and at least `8 * k * d ^ (2 * r + 1)` edges (for `d ≥ 16`) or
   `8 * k * 16 ^ (2 * r + 1)` edges (for `d < 16`), and the corollary that `G(n, d/n)` is
   a.a.s. contained in a deterministic graph class of bounded expansion.

## Main definitions

- `HasShortPath`: existence of a simple path of length at most `r` between two vertices.
- `HasDenseShallowMinor`: existence of an $r$-shallow topological minor on `Fin k` with at
  least `m` edges.

## Main results

- `lemma_pathr`: Lemma 1 (`\label{lem:pathr}`, `main.tex:327-349`).
- `thm_bounded_exp_prob_ge16`, `thm_bounded_exp_prob_lt16`, `thm_bounded_exp_aas`:
  Theorem 1 (`\label{thm:bounded_exp}`, `main.tex:355-408`).
-/

public section

open Filter MeasureTheory SimpleGraph
open scoped ENNReal NNReal

namespace Papers.arxiv_1709_09152

/-! ### 1. Lemma 1 (`\label{lem:pathr}`): Short Path Probability Bounds -/

section LemmaPathR

/-- Existence of a simple path of length at most `r` between `u` and `v` in `G`. -/
def HasShortPath {V : Type*} (G : SimpleGraph V) (r : ℕ) (u v : V) : Prop :=
  ∃ p : G.Walk u v, p.IsPath ∧ p.length ≤ r

private lemma sum_pow_Icc_le {d : ℝ} (hd : 2 ≤ d) (r : ℕ) :
    ∑ ℓ ∈ Finset.Icc 1 r, d ^ ℓ ≤ 2 * d ^ r := by
  induction r with
  | zero => simp
  | succ r ih =>
    have hIcc : Finset.Icc 1 (r + 1) = insert (r + 1) (Finset.Icc 1 r) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.sum_insert (by simp)]
    have hstep : 2 * d ^ r ≤ d * d ^ r :=
      mul_le_mul_of_nonneg_right hd (pow_nonneg (by linarith) r)
    calc d ^ (r + 1) + ∑ ℓ ∈ Finset.Icc 1 r, d ^ ℓ
        ≤ d ^ (r + 1) + 2 * d ^ r := add_le_add_right ih _
      _ ≤ d ^ (r + 1) + d * d ^ r := add_le_add_right hstep _
      _ = 2 * d ^ (r + 1) := by rw [pow_succ']; ring

/-- Walk edges along an explicit sequence of `m` internal vertices between `u` and `v`. -/
private def seqEdges {n : ℕ} (u v : Fin n) {m : ℕ} (w : Fin m → Fin n) :
    Fin (m + 1) → Sym2 (Fin n) :=
  fun i ↦
    let a : Fin n := if h0 : i.val = 0 then u else w ⟨i.val - 1, by omega⟩
    let b : Fin n := if hm : i.val = m then v else w ⟨i.val, by omega⟩
    s(a, b)

private lemma path_gives_seqEdges {n : ℕ} {G : SimpleGraph (Fin n)} {u v : Fin n}
    {m : ℕ} (p : G.Walk u v) (hp : p.IsPath) (hlen : p.length = m + 1) :
    ∃ w : Fin m → Fin n,
      (∀ i : Fin (m + 1), ¬ (seqEdges u v w i).IsDiag) ∧
      Function.Injective (seqEdges u v w) ∧
      ∀ i : Fin (m + 1), seqEdges u v w i ∈ G.edgeSet := by
  have hsupp_len : p.support.length = m + 2 := by rw [Walk.length_support, hlen]
  let w : Fin m → Fin n := fun i ↦ p.getVert (i.val + 1)
  have hseq_eq : ∀ i : Fin (m + 1),
      seqEdges u v w i = s(p.getVert i.val, p.getVert (i.val + 1)) := by
    intro i
    dsimp only [seqEdges]
    have ha : (if h0 : i.val = 0 then u else w ⟨i.val - 1, by omega⟩) = p.getVert i.val := by
      by_cases h0 : i.val = 0
      · simp [h0]
      · simp [h0, w, Nat.sub_add_cancel (Nat.pos_of_ne_zero h0)]
    have hb : (if hm : i.val = m then v else w ⟨i.val, by omega⟩) = p.getVert (i.val + 1) := by
      by_cases hm : i.val = m
      · rw [dite_eq_left hm, hm, ← hlen, Walk.getVert_length]
      · simp [hm, w]
    rw [ha, hb]
  have hadj : ∀ i : Fin (m + 1), G.Adj (p.getVert i.val) (p.getVert (i.val + 1)) := fun i ↦
    p.adj_getVert_succ (by omega)
  have hget_inj : ∀ a b : ℕ, a ≤ m + 1 → b ≤ m + 1 → p.getVert a = p.getVert b → a = b := by
    intro a b ha hb heq
    have ha' : a < p.support.length := by omega
    have hb' : b < p.support.length := by omega
    have hga : p.getVert a = p.support[a]'ha' := p.getVert_eq_support_getElem (by omega)
    have hgb : p.getVert b = p.support[b]'hb' := p.getVert_eq_support_getElem (by omega)
    rw [hga, hgb] at heq
    exact (List.Nodup.getElem_inj_iff hp.support_nodup).mp heq
  refine ⟨w, ?_, ?_, ?_⟩
  · intro i
    rw [hseq_eq i, Sym2.mk_isDiag_iff]
    exact (hadj i).ne
  · intro i j hij
    rw [hseq_eq i, hseq_eq j, Sym2.eq_iff] at hij
    rcases hij with ⟨h1, _⟩ | ⟨h1, h2⟩
    · exact Fin.ext (hget_inj i.val j.val (by omega) (by omega) h1)
    · have e1 := hget_inj i.val (j.val + 1) (by omega) (by omega) h1
      have e2 := hget_inj (i.val + 1) j.val (by omega) (by omega) h2
      omega
  · intro i
    rw [hseq_eq i]
    exact hadj i

private lemma prob_exists_path_length_eq_le {n : ℕ} (hn : 0 < n) {d : ℝ} (hd0 : 0 ≤ d)
    (hdn : d ≤ n) {u v : Fin n} (ℓ : ℕ) (hℓ : 1 ≤ ℓ) :
    G(Fin n, edgeProb d n).real
      {G : SimpleGraph (Fin n) | ∃ p : G.Walk u v, p.IsPath ∧ p.length = ℓ} ≤
      d ^ ℓ / (n : ℝ) := by
  classical
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hℓ
  let good (w : Fin m → Fin n) : Prop :=
    (∀ i : Fin (m + 1), ¬ (seqEdges u v w i).IsDiag) ∧ Function.Injective (seqEdges u v w)
  let ev (w : Fin m → Fin n) : Set (SimpleGraph (Fin n)) :=
    {G | good w ∧ ∀ i : Fin (m + 1), seqEdges u v w i ∈ G.edgeSet}
  have hsub : {G : SimpleGraph (Fin n) | ∃ p : G.Walk u v, p.IsPath ∧ p.length = m + 1} ⊆
      ⋃ w ∈ (Finset.univ : Finset (Fin m → Fin n)), ev w := by
    rintro G ⟨p, hp, hlen⟩
    obtain ⟨w, hnd, hinj, hedges⟩ := path_gives_seqEdges p hp hlen
    exact Set.mem_biUnion (Finset.mem_univ w) ⟨⟨hnd, hinj⟩, hedges⟩
  have hev_le : ∀ w : Fin m → Fin n,
      G(Fin n, edgeProb d n).real (ev w) ≤ (d / (n : ℝ)) ^ (m + 1) := by
    intro w
    by_cases hg : good w
    · let S : Finset {e : Sym2 (Fin n) // ¬ e.IsDiag} :=
        Finset.univ.image (fun i : Fin (m + 1) ↦ ⟨seqEdges u v w i, hg.1 i⟩)
      have hScard : S.card = m + 1 := by
        rw [Finset.card_image_of_injective _ (fun i j hij ↦ hg.2 (congrArg Subtype.val hij)),
          Finset.card_univ, Fintype.card_fin]
      have heq : ev w = {G : SimpleGraph (Fin n) | ∀ e ∈ S, e.1 ∈ G.edgeSet} := by
        ext G
        simp only [ev, S, Set.mem_ofPred_eq, Finset.mem_image, Finset.mem_univ, true_and,
          forall_exists_index, forall_apply_eq_imp_iff, hg, true_and]
      rw [heq, binomialRandom_real_edgeSubset, hScard, coe_edgeProb hd0 hdn]
    · have hempty : ev w = ∅ := by ext G; simp [ev, hg]
      rw [hempty, measureReal_empty]
      exact pow_nonneg (div_nonneg hd0 (Nat.cast_nonneg n)) _
  calc G(Fin n, edgeProb d n).real
        {G : SimpleGraph (Fin n) | ∃ p : G.Walk u v, p.IsPath ∧ p.length = m + 1}
      ≤ G(Fin n, edgeProb d n).real (⋃ w ∈ (Finset.univ : Finset (Fin m → Fin n)), ev w) :=
        measureReal_mono hsub (measure_ne_top _ _)
    _ ≤ ∑ w ∈ (Finset.univ : Finset (Fin m → Fin n)), G(Fin n, edgeProb d n).real (ev w) :=
        measureReal_biUnion_finset_le _ _
    _ ≤ ∑ _w ∈ (Finset.univ : Finset (Fin m → Fin n)), (d / (n : ℝ)) ^ (m + 1) :=
        Finset.sum_le_sum fun w _ ↦ hev_le w
    _ = ((n : ℝ) ^ m) * (d / (n : ℝ)) ^ (m + 1) := by
        simp [Finset.sum_const, Fintype.card_fin]
    _ = d ^ (m + 1) / (n : ℝ) := by
        have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
        rw [div_pow, pow_succ (n : ℝ) m]
        field_simp [hn_ne]

/-- **Lemma 1 (`\label{lem:pathr}`, `main.tex:327-349`)**:
For distinct vertices `u ≠ v` in `G(n, d/n)` with `2 ≤ d ≤ n` and `1 ≤ r`, the probability
`p_r` that there is a path of length at most `r` between `u` and `v` satisfies
`d / n ≤ p_r ≤ 2 * d ^ r / n`. -/
theorem lemma_pathr {n r : ℕ} {d : ℝ} (hn : 0 < n) (hd : 2 ≤ d) (hdn : d ≤ n)
    (hr : 1 ≤ r) {u v : Fin n} (huv : u ≠ v) :
    d / (n : ℝ) ≤ G(Fin n, edgeProb d n).real {G : SimpleGraph (Fin n) | HasShortPath G r u v} ∧
      G(Fin n, edgeProb d n).real {G : SimpleGraph (Fin n) | HasShortPath G r u v} ≤
        2 * d ^ r / (n : ℝ) := by
  classical
  have hd0 : 0 ≤ d := by linarith
  constructor
  · let e : {e : Sym2 (Fin n) // ¬ e.IsDiag} := ⟨s(u, v), Sym2.mk_isDiag_iff.not.mpr huv⟩
    have hsub : {G : SimpleGraph (Fin n) | ∀ x ∈ ({e} : Finset _), x.1 ∈ G.edgeSet} ⊆
        {G : SimpleGraph (Fin n) | HasShortPath G r u v} := by
      intro G hG
      have hadj : G.Adj u v := hG e (Finset.mem_singleton_self e)
      refine ⟨Walk.cons hadj Walk.nil, Walk.IsPath.cons Walk.IsPath.nil (by simp [huv]), ?_⟩
      simpa using hr
    calc d / (n : ℝ) = (edgeProb d n : ℝ) ^ (({e} : Finset _).card) := by
          simp [coe_edgeProb hd0 hdn]
      _ = G(Fin n, edgeProb d n).real
            {G : SimpleGraph (Fin n) | ∀ x ∈ ({e} : Finset _), x.1 ∈ G.edgeSet} :=
          (binomialRandom_real_edgeSubset (edgeProb d n) {e}).symm
      _ ≤ G(Fin n, edgeProb d n).real {G : SimpleGraph (Fin n) | HasShortPath G r u v} :=
          measureReal_mono hsub (measure_ne_top _ _)
  · have hsub : {G : SimpleGraph (Fin n) | HasShortPath G r u v} ⊆
        ⋃ ℓ ∈ Finset.Icc 1 r,
          {G : SimpleGraph (Fin n) | ∃ p : G.Walk u v, p.IsPath ∧ p.length = ℓ} := by
      rintro G ⟨p, hp, hlen⟩
      have hpos : 1 ≤ p.length := by
        cases p with
        | nil => exact absurd rfl huv
        | cons _ _ => simp
      exact Set.mem_biUnion (Finset.mem_Icc.mpr ⟨hpos, hlen⟩) ⟨p, hp, rfl⟩
    calc G(Fin n, edgeProb d n).real {G : SimpleGraph (Fin n) | HasShortPath G r u v}
        ≤ G(Fin n, edgeProb d n).real
            (⋃ ℓ ∈ Finset.Icc 1 r,
              {G : SimpleGraph (Fin n) | ∃ p : G.Walk u v, p.IsPath ∧ p.length = ℓ}) :=
          measureReal_mono hsub (measure_ne_top _ _)
      _ ≤ ∑ ℓ ∈ Finset.Icc 1 r,
            G(Fin n, edgeProb d n).real
              {G : SimpleGraph (Fin n) | ∃ p : G.Walk u v, p.IsPath ∧ p.length = ℓ} :=
          measureReal_biUnion_finset_le _ _
      _ ≤ ∑ ℓ ∈ Finset.Icc 1 r, d ^ ℓ / (n : ℝ) :=
          Finset.sum_le_sum fun ℓ hℓ ↦
            prob_exists_path_length_eq_le hn hd0 hdn ℓ (Finset.mem_Icc.mp hℓ).1
      _ = (∑ ℓ ∈ Finset.Icc 1 r, d ^ ℓ) / (n : ℝ) := (Finset.sum_div _ _ _).symm
      _ ≤ 2 * d ^ r / (n : ℝ) :=
          div_le_div_of_nonneg_right (sum_pow_Icc_le hd r) (Nat.cast_nonneg n)

end LemmaPathR

/-! ### 2. Theorem 1 (`\label{thm:bounded_exp}`): Quantitative Bounds and Bounded Expansion -/

section TheoremBoundedExp

/-- Existence of an $r$-shallow topological minor of `G` on `k` vertices with at least `m`
edges (as a real threshold `m`, matching `8 * k * d ^ (2 * r + 1)`). -/
def HasDenseShallowMinor {V : Type*} (G : SimpleGraph V) (r k : ℕ) (m : ℝ) : Prop :=
  ∃ H : SimpleGraph (Fin k), IsShallowTopologicalMinor r H G ∧
    m ≤ ((by classical exact H.edgeFinset.card : ℕ) : ℝ)

private lemma hasDenseShallowMinor_mono {V : Type*} {G₁ G₂ : SimpleGraph V} (hle : G₁ ≤ G₂)
    {r k : ℕ} {m : ℝ} (h : HasDenseShallowMinor G₁ r k m) :
    HasDenseShallowMinor G₂ r k m :=
  let ⟨H, hHG, hm⟩ := h; ⟨H, hHG.mono_right hle, hm⟩

/-- Elementary binomial upper bound `a.choose b ≤ (e * a / b) ^ b` for `0 < b`. -/
private lemma choose_le_exp_pow {a b : ℕ} (hb : 0 < b) :
    (a.choose b : ℝ) ≤ (Real.exp 1 * (a : ℝ) / (b : ℝ)) ^ b := by
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · rw [Nat.choose_eq_zero_of_lt hb]
    simp only [Nat.cast_zero, mul_zero, zero_div]
    exact pow_nonneg le_rfl b
  · have ha_pos : (0 : ℝ) < a := Nat.cast_pos.mpr ha
    have hb_pos : (0 : ℝ) < b := Nat.cast_pos.mpr hb
    let x : ℝ := (b : ℝ) / (a : ℝ)
    have hx_pos : 0 < x := div_pos hb_pos ha_pos
    have hterm : (a.choose b : ℝ) * x ^ b ≤ (1 + x) ^ a := by
      by_cases hba : b ≤ a
      · have hbin := add_pow x 1 a
        rw [add_comm] at hbin
        rw [hbin]
        have hmem : b ∈ Finset.range (a + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hba)
        have hle := Finset.single_le_sum
          (f := fun j ↦ x ^ j * 1 ^ (a - j) * (a.choose j : ℝ))
          (fun j _ ↦ by positivity) hmem
        simpa [mul_comm, mul_left_comm, mul_assoc] using hle
      · rw [Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge hba)]
        simp only [Nat.cast_zero, zero_mul]
        positivity
    have hexp : (1 + x) ^ a ≤ Real.exp (a * x) := by
      calc (1 + x) ^ a ≤ (Real.exp x) ^ a :=
            pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp x]) a
        _ = Real.exp (a * x) := (Real.exp_nat_mul x a).symm
    have hax : (a : ℝ) * x = b := by
      dsimp only [x]; field_simp [ha_pos.ne']
    rw [hax] at hexp
    have hexp_pow : Real.exp (b : ℝ) = (Real.exp 1) ^ b := by
      rw [← Real.exp_nat_mul, mul_one]
    have h1 : (a.choose b : ℝ) * x ^ b ≤ (Real.exp 1) ^ b := by
      rw [← hexp_pow]; exact hterm.trans hexp
    have hxb : 0 < x ^ b := pow_pos hx_pos b
    have hdiv : (a.choose b : ℝ) ≤ (Real.exp 1) ^ b / x ^ b :=
      (le_div_iff₀ hxb).mpr h1
    refine hdiv.trans_eq ?_
    rw [← div_pow]
    congr 1
    simp only [x]
    field_simp [ha_pos.ne', hb_pos.ne']

/-- Probability that `G(n, d/n)` has a fixed `r`-shallow topological minor edge set `S` on a
fixed `k`-element nail embedding `f` is bounded by `(2 * d ^ (2 * r + 1) / n) ^ S.card`. -/
private lemma prob_fixed_nails_edges_le {n k r : ℕ} {d : ℝ} (hn : 0 < n) (hd : 2 ≤ d)
    (hdn : d ≤ n) (f : Fin k ↪ Fin n) (S : Finset {e : Sym2 (Fin k) // ¬ e.IsDiag}) :
    G(Fin n, edgeProb d n).real
      {G : SimpleGraph (Fin n) |
        ∃ (H : SimpleGraph (Fin k)),
          IsShallowTopologicalMinorModel r H G f ∧ ∀ e ∈ S, e.1 ∈ H.edgeSet} ≤
      (2 * d ^ (2 * r + 1) / (n : ℝ)) ^ S.card := by
  classical
  let F : {e : Sym2 (Fin k) // ¬ e.IsDiag} →
      Set ({e : Sym2 (Fin n) // ¬ e.IsDiag} → Bool) := fun e ↦
    {ω | HasShortPath (graphEdgeEquiv (Fin n) ω) (2 * r + 1) (f e.1.out.1) (f e.1.out.2)}
  have hF_inc : ∀ e ∈ S, IsIncreasingEvent (F e) := by
    intro e _
    rw [isIncreasingEvent_iff]
    intro ω₁ ω₂ hle ⟨p, hp, hlen⟩
    have hG := graphEdgeEquiv_mono hle
    exact ⟨p.mapLe hG, hp.mapLe hG, by simpa only [Walk.length_mapLe] using hlen⟩
  have hsub : (graphEdgeEquiv (Fin n)) ⁻¹'
      {G : SimpleGraph (Fin n) |
        ∃ H : SimpleGraph (Fin k),
          IsShallowTopologicalMinorModel r H G f ∧ ∀ e ∈ S, e.1 ∈ H.edgeSet} ⊆
      disjOccFamily S F := by
    rintro ω ⟨H, hmod, hS⟩
    obtain ⟨_, P, _, hpath, hlen, _, hdisj⟩ :=
      (isShallowTopologicalMinorModel_iff r H (graphEdgeEquiv (Fin n) ω) f).mp hmod
    have hadj_e : ∀ e ∈ S, H.Adj e.1.out.1 e.1.out.2 := by
      intro e he
      have hmem := hS e he
      rw [← Quot.out_eq e.1] at hmem
      exact hmem
    let W : {e : Sym2 (Fin k) // ¬ e.IsDiag} → Finset {e : Sym2 (Fin n) // ¬ e.IsDiag} :=
      fun e ↦ if he : e ∈ S then
        Finset.univ.filter (fun g ↦ g.1 ∈ (P (hadj_e e he)).edges)
      else ∅
    rw [mem_disjOccFamily_iff]
    refine ⟨W, ?_, ?_⟩
    · intro e₁ he₁ e₂ he₂ hne
      rw [Finset.disjoint_left]
      intro g hg₁ hg₂
      simp only [W, he₁, he₂, ↓reduceDIte, Finset.mem_filter, Finset.mem_univ, true_and] at hg₁ hg₂
      rcases g with ⟨g, hg⟩
      induction g using Sym2.ind with
      | _ x y =>
        have hxy : x ≠ y := Sym2.mk_isDiag_iff.not.mp hg
        have hx₁ := Walk.fst_mem_support_of_mem_edges _ hg₁
        have hy₁ := Walk.snd_mem_support_of_mem_edges _ hg₁
        have hx₂ := Walk.fst_mem_support_of_mem_edges _ hg₂
        have hy₂ := Walk.snd_mem_support_of_mem_edges _ hg₂
        have hsne : s(e₁.1.out.1, e₁.1.out.2) ≠ s(e₂.1.out.1, e₂.1.out.2) := by
          have hq1 : s(e₁.1.out.1, e₁.1.out.2) = e₁.1 := Quot.out_eq e₁.1
          have hq2 : s(e₂.1.out.1, e₂.1.out.2) = e₂.1 := Quot.out_eq e₂.1
          rw [hq1, hq2]
          exact fun h ↦ hne (Subtype.ext h)
        have hdx := hdisj (hadj_e e₁ he₁) (hadj_e e₂ he₂) hsne x hx₁ hx₂
        have hdy := hdisj (hadj_e e₁ he₁) (hadj_e e₂ he₂) hsne y hy₁ hy₂
        have hpair₁ : s(x, y) = s(f e₁.1.out.1, f e₁.1.out.2) := by
          rcases hdx.1 with rfl | rfl <;> rcases hdy.1 with rfl | rfl
          · exact absurd rfl hxy
          · rfl
          · exact Sym2.eq_swap
          · exact absurd rfl hxy
        have hpair₂ : s(x, y) = s(f e₂.1.out.1, f e₂.1.out.2) := by
          rcases hdx.2 with rfl | rfl <;> rcases hdy.2 with rfl | rfl
          · exact absurd rfl hxy
          · rfl
          · exact Sym2.eq_swap
          · exact absurd rfl hxy
        have hEq : s(f e₁.1.out.1, f e₁.1.out.2) = s(f e₂.1.out.1, f e₂.1.out.2) :=
          hpair₁.symm.trans hpair₂
        apply hsne
        rcases Sym2.eq_iff.mp hEq with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [f.injective h1, f.injective h2]
        · rw [f.injective h1, f.injective h2, Sym2.eq_swap]
    · intro e he
      let q := P (hadj_e e he)
      let ω' : {e : Sym2 (Fin n) // ¬ e.IsDiag} → Bool := fun g ↦ ω g && decide (g ∈ W e)
      have htrans : ∀ {a b : Fin n} (p : (graphEdgeEquiv (Fin n) ω).Walk a b),
          (∀ x y, s(x, y) ∈ p.edges → s(x, y) ∈ q.edges) →
          ∃ p' : (graphEdgeEquiv (Fin n) ω').Walk a b,
            p'.support = p.support ∧ p'.length = p.length := by
        intro a b p
        induction p with
        | nil => intro _; exact ⟨Walk.nil, rfl, rfl⟩
        | @cons a c b hac p' ih =>
          intro hpe
          have hmemq : s(a, c) ∈ q.edges := hpe a c (by simp)
          have hadj' : (graphEdgeEquiv (Fin n) ω').Adj a c := by
            rw [graphEdgeEquiv_adj]
            refine ⟨hac.ne, ?_⟩
            have hω : ω ⟨s(a, c), Sym2.mk_isDiag_iff.not.mpr hac.ne⟩ = true :=
              (graphEdgeEquiv_mem_edgeSet ω _).mp hac
            have hW : ⟨s(a, c), Sym2.mk_isDiag_iff.not.mpr hac.ne⟩ ∈ W e := by
              simp only [W, he, ↓reduceDIte, Finset.mem_filter, Finset.mem_univ, true_and]
              exact hmemq
            simp [ω', hω, hW]
          obtain ⟨r', hr_supp, hr_len⟩ := ih (fun x y hxy ↦ hpe x y (by simp [hxy]))
          exact ⟨Walk.cons hadj' r', by simp [hr_supp], by simp [hr_len]⟩
      obtain ⟨q', hq'_supp, hq'_len⟩ := htrans q (fun _ _ h ↦ h)
      refine ⟨q', ?_, hq'_len.symm ▸ hlen (hadj_e e he)⟩
      rw [Walk.isPath_def, hq'_supp]
      exact (hpath (hadj_e e he)).support_nodup
  rw [binomialRandom_real_eq_bernProb]
  have h1 := bernProb_mono_set (edgeProb d n).2.1 (edgeProb d n).2.2 hsub
  have h2 := bernProb_disjOccFamily_le (edgeProb d n).2.1 (edgeProb d n).2.2 S F hF_inc
  refine (h1.trans h2).trans ?_
  have hfactor : ∀ e : {e : Sym2 (Fin k) // ¬ e.IsDiag},
      bernProb (edgeProb d n : ℝ) (F e) ≤ 2 * d ^ (2 * r + 1) / (n : ℝ) := by
    intro e
    have hne : f e.1.out.1 ≠ f e.1.out.2 := by
      intro heq
      have hsame : e.1.out.1 = e.1.out.2 := f.injective heq
      have hdiag : e.1.IsDiag := by
        rw [← Quot.out_eq e.1]
        exact Sym2.mk_isDiag_iff.mpr hsame
      exact e.2 hdiag
    have hbridge : bernProb (edgeProb d n : ℝ) (F e) =
        G(Fin n, edgeProb d n).real
          {G : SimpleGraph (Fin n) | HasShortPath G (2 * r + 1) (f e.1.out.1) (f e.1.out.2)} := by
      have hFe : F e = (graphEdgeEquiv (Fin n)) ⁻¹'
          {G : SimpleGraph (Fin n) | HasShortPath G (2 * r + 1) (f e.1.out.1) (f e.1.out.2)} := rfl
      rw [hFe, binomialRandom_real_eq_bernProb]
    rw [hbridge]
    exact (lemma_pathr hn hd hdn (by omega) hne).2
  have hprod_le : ∀ T : Finset {e : Sym2 (Fin k) // ¬ e.IsDiag},
      ∏ e ∈ T, bernProb (edgeProb d n : ℝ) (F e) ≤ (2 * d ^ (2 * r + 1) / (n : ℝ)) ^ T.card := by
    intro T
    induction T using Finset.induction_on with
    | empty => simp
    | @insert a t hat ih =>
      rw [Finset.prod_insert hat, Finset.card_insert_of_notMem hat, pow_succ']
      exact mul_le_mul (hfactor a) ih
        (Finset.prod_nonneg fun e _ ↦ bernProb_nonneg (edgeProb d n).2.1 (edgeProb d n).2.2 (F e))
        (by positivity)
  exact hprod_le S

private lemma exp_33_div_8_32_lt_half :
    Real.exp 1 ^ 33 / (8 : ℝ) ^ 32 < 1 / 2 := by
  have he : Real.exp 1 < 2.72 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have hpow : Real.exp 1 ^ 33 < (2.72 : ℝ) ^ 33 :=
    pow_lt_pow_left₀ he (Real.exp_pos 1).le (by norm_num)
  have hnum : (2.72 : ℝ) ^ 33 < (8 : ℝ) ^ 32 / 2 := by norm_num
  rw [div_lt_iff₀ (by positivity)]
  linarith

/-- **Theorem 1 (`\label{thm:bounded_exp}`, `main.tex:355-362`, case `d ≥ 16`)**:
For `16 ≤ d ≤ n`, `r ≥ 0`, and `k ≥ 0`, the probability that `G(n, d/n)` contains an
`r`-shallow topological minor of size `k` and at least `8 * k * d ^ (2 * r + 1)` edges is
at most `max ((n : ℝ) ^ (-(2 * k : ℝ))) ((2 : ℝ) ^ (-((n : ℝ) ^ ((2 : ℝ) / 3))))`. -/
theorem thm_bounded_exp_prob_ge16 {n r k : ℕ} {d : ℝ} (hd : 16 ≤ d) (hdn : d ≤ n) :
    G(Fin n, edgeProb d n).real
      {G : SimpleGraph (Fin n) | HasDenseShallowMinor G r k (8 * (k : ℝ) * d ^ (2 * r + 1))} ≤
      max ((n : ℝ) ^ (-(2 * (k : ℝ)))) ((2 : ℝ) ^ (-((n : ℝ) ^ ((2 : ℝ) / 3)))) := by
  classical
  have hd2 : 2 ≤ d := by linarith
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · have h1 : (1 : ℝ) ≤ (n : ℝ) ^ (-(2 * ((0 : ℕ) : ℝ))) := by simp
    exact (binomialRandom_real_le_one (edgeProb d n) _).trans (h1.trans (le_max_left _ _))
  have hn : 0 < n := by
    have : (0 : ℝ) < n := by linarith
    exact_mod_cast this
  let q : ℕ := 2 * r + 1
  let m : ℕ := Nat.ceil (8 * (k : ℝ) * d ^ q)
  have hm_ge : 8 * (k : ℝ) * d ^ q ≤ (m : ℝ) := Nat.le_ceil _
  have hm_pos : 0 < m := by
    have hpos : (0 : ℝ) < 8 * (k : ℝ) * d ^ q := by positivity
    exact_mod_cast lt_of_lt_of_le hpos hm_ge
  by_cases hkn : k ≤ n
  swap
  · have hempty : {G : SimpleGraph (Fin n) |
        HasDenseShallowMinor G r k (8 * (k : ℝ) * d ^ q)} = ∅ := by
      ext G
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨H, hHG, _⟩
      have hle := hHG.card_le
      simp only [Fintype.card_fin] at hle
      exact hkn hle
    rw [hempty, measureReal_empty]
    exact le_trans (by positivity) (le_max_right _ _)
  by_cases hmk : m ≤ k.choose 2
  swap
  · have hempty : {G : SimpleGraph (Fin n) |
        HasDenseShallowMinor G r k (8 * (k : ℝ) * d ^ q)} = ∅ := by
      ext G
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨H, _, hcard⟩
      have hle : H.edgeFinset.card ≤ k.choose 2 := by
        simpa using H.card_edgeFinset_le_card_choose_two
      have hm_le_card : m ≤ H.edgeFinset.card := Nat.ceil_le.mpr hcard
      exact hmk (hm_le_card.trans hle)
    rw [hempty, measureReal_empty]
    exact le_trans (by positivity) (le_max_right _ _)
  let nailSets : Finset (Finset (Fin n)) := Finset.univ.powersetCard k
  let edgeSets : Finset (Finset {e : Sym2 (Fin k) // ¬ e.IsDiag}) := Finset.univ.powersetCard m
  let ev (U : Finset (Fin n)) (S : Finset {e : Sym2 (Fin k) // ¬ e.IsDiag}) :
      Set (SimpleGraph (Fin n)) :=
    {G | ∃ (hU : U.card = k) (H : SimpleGraph (Fin k)),
      IsShallowTopologicalMinorModel r H G (U.orderEmbOfFin hU).toEmbedding ∧
      ∀ e ∈ S, e.1 ∈ H.edgeSet}
  have hcover : {G : SimpleGraph (Fin n) | HasDenseShallowMinor G r k (8 * (k : ℝ) * d ^ q)} ⊆
      ⋃ p ∈ nailSets ×ˢ edgeSets, ev p.1 p.2 := by
    rintro G ⟨H, hHG, hcard⟩
    obtain ⟨f, hf_mod⟩ := (isShallowTopologicalMinor_iff r H G).mp hHG
    obtain ⟨hf_inj, P, hsymm, hpath, hlen, havoid, hdisj⟩ :=
      (isShallowTopologicalMinorModel_iff r H G f).mp hf_mod
    let U : Finset (Fin n) := Finset.univ.image f
    have hU : U.card = k := by
      rw [Finset.card_image_of_injective _ hf_inj, Finset.card_univ, Fintype.card_fin]
    let emb : Fin k ↪o Fin n := U.orderEmbOfFin hU
    have hmem_f : ∀ i : Fin k, ∃ j : Fin k, f j = emb i := by
      intro i
      have h1 : emb i ∈ U := Finset.orderEmbOfFin_mem U hU i
      simpa [U] using h1
    let σfun : Fin k → Fin k := fun i ↦ (hmem_f i).choose
    have hσ_spec : ∀ i : Fin k, f (σfun i) = emb i := fun i ↦ (hmem_f i).choose_spec
    have hσ_inj : Function.Injective σfun := by
      intro i j hij
      exact emb.injective (by rw [← hσ_spec i, ← hσ_spec j, hij])
    let σ : Equiv.Perm (Fin k) :=
      Equiv.ofBijective σfun ((Finite.injective_iff_bijective).mp hσ_inj)
    have hσ_emb : ∀ i : Fin k, f (σ i) = emb.toEmbedding i := fun i ↦ hσ_spec i
    let H' : SimpleGraph (Fin k) := H.comap σ
    let P' : ∀ ⦃u v : Fin k⦄, H'.Adj u v → G.Walk (emb.toEmbedding u) (emb.toEmbedding v) :=
      fun u v e ↦ (P (show H.Adj (σ u) (σ v) from e)).copy (hσ_emb u) (hσ_emb v)
    have hH'_mod : IsShallowTopologicalMinorModel r H' G emb.toEmbedding := by
      rw [isShallowTopologicalMinorModel_iff]
      refine ⟨emb.injective, P', ?_, ?_, ?_, ?_, ?_⟩
      · intro u v e
        have hrc : ∀ {a b a' b' : Fin n} (p : G.Walk a b) (ha : a = a') (hb : b = b'),
            (p.copy ha hb).reverse = p.reverse.copy hb ha := by
          rintro _ _ _ _ p rfl rfl; rfl
        change (P (show H.Adj (σ v) (σ u) from e.symm)).copy (hσ_emb v) (hσ_emb u) =
          ((P (show H.Adj (σ u) (σ v) from e)).copy (hσ_emb u) (hσ_emb v)).reverse
        rw [hrc]
        congr 1
        exact hsymm (show H.Adj (σ u) (σ v) from e)
      · intro u v e
        rw [Walk.isPath_def]
        simpa only [P', Walk.support_copy] using
          (hpath (show H.Adj (σ u) (σ v) from e)).support_nodup
      · intro u v e
        simpa only [P', Walk.length_copy] using hlen (show H.Adj (σ u) (σ v) from e)
      · intro u v e w hw
        simp only [P', Walk.support_copy] at hw
        rw [← hσ_emb w] at hw
        rcases havoid (show H.Adj (σ u) (σ v) from e) (σ w) hw with h1 | h2
        · exact Or.inl (σ.injective h1)
        · exact Or.inr (σ.injective h2)
      · intro u₁ v₁ u₂ v₂ e₁ e₂ hne z hz₁ hz₂
        simp only [P', Walk.support_copy] at hz₁ hz₂
        have hsne : s(σ u₁, σ v₁) ≠ s(σ u₂, σ v₂) := by
          intro heq; apply hne
          rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · rw [σ.injective h1, σ.injective h2]
          · rw [σ.injective h1, σ.injective h2, Sym2.eq_swap]
        have hdj := hdisj (show H.Adj (σ u₁) (σ v₁) from e₁)
          (show H.Adj (σ u₂) (σ v₂) from e₂) hsne z hz₁ hz₂
        rw [hσ_emb u₁, hσ_emb v₁, hσ_emb u₂, hσ_emb v₂] at hdj
        exact hdj
    have hH'_card : H'.edgeFinset.card = H.edgeFinset.card := by
      refine Finset.card_bij (fun e _ ↦ Sym2.map σ e) ?_ ?_ ?_
      · intro e he
        induction e using Sym2.ind with
        | _ u v =>
          rw [SimpleGraph.mem_edgeFinset] at he ⊢
          exact he
      · intro e₁ _ e₂ _ heq
        exact Sym2.map.injective σ.injective heq
      · intro e he
        induction e using Sym2.ind with
        | _ u v =>
          refine ⟨s(σ.symm u, σ.symm v), ?_, by simp⟩
          rw [SimpleGraph.mem_edgeFinset] at he ⊢
          change H.Adj (σ (σ.symm u)) (σ (σ.symm v))
          simpa using he
    let allEdges : Finset {e : Sym2 (Fin k) // ¬ e.IsDiag} :=
      Finset.univ.filter (fun e ↦ e.1 ∈ H'.edgeSet)
    have hall_card : allEdges.card = H'.edgeFinset.card := by
      refine Finset.card_bij (fun e _ ↦ e.1) ?_ ?_ ?_
      · intro e he; exact SimpleGraph.mem_edgeFinset.mpr (Finset.mem_filter.mp he).2
      · intro e₁ _ e₂ _ h; exact Subtype.ext h
      · intro e he
        rw [SimpleGraph.mem_edgeFinset] at he
        exact ⟨⟨e, H'.not_isDiag_of_mem_edgeSet he⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩, rfl⟩
    have hm_le_all : m ≤ allEdges.card := by
      rw [hall_card, hH'_card]
      exact Nat.ceil_le.mpr hcard
    obtain ⟨S, hS_sub, hS_card⟩ := Finset.exists_subset_card_eq hm_le_all
    refine Set.mem_biUnion (x := (U, S))
      (Finset.mem_product.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ U, hU⟩,
        Finset.mem_powersetCard.mpr ⟨Finset.subset_univ S, hS_card⟩⟩) ?_
    exact ⟨hU, H', hH'_mod, fun e he ↦ (Finset.mem_filter.mp (hS_sub he)).2⟩
  have hbound_pair : ∀ p ∈ nailSets ×ˢ edgeSets,
      G(Fin n, edgeProb d n).real (ev p.1 p.2) ≤ (2 * d ^ q / (n : ℝ)) ^ m := by
    intro ⟨U, S⟩ hp
    have hU : U.card = k := (Finset.mem_powersetCard.mp (Finset.mem_product.mp hp).1).2
    have hS : S.card = m := (Finset.mem_powersetCard.mp (Finset.mem_product.mp hp).2).2
    have hev_eq : ev U S =
        {G : SimpleGraph (Fin n) |
          ∃ H : SimpleGraph (Fin k),
            IsShallowTopologicalMinorModel r H G (U.orderEmbOfFin hU).toEmbedding ∧
            ∀ e ∈ S, e.1 ∈ H.edgeSet} := by
      ext G; simp [ev, hU]
    rw [hev_eq, ← hS]
    exact prob_fixed_nails_edges_le hn hd2 hdn (U.orderEmbOfFin hU).toEmbedding S
  have hcard_prod : (nailSets ×ˢ edgeSets).card = n.choose k * (k.choose 2).choose m := by
    rw [Finset.card_product, Finset.card_powersetCard, Finset.card_powersetCard,
      Finset.card_univ, Finset.card_univ, Fintype.card_fin]
    have hcd : Fintype.card {e : Sym2 (Fin k) // ¬ e.IsDiag} = k.choose 2 := by
      simpa using card_nonDiagSym2 (Fin k)
    rw [hcd]
  have hprob_comb : G(Fin n, edgeProb d n).real
      {G : SimpleGraph (Fin n) | HasDenseShallowMinor G r k (8 * (k : ℝ) * d ^ q)} ≤
      (n.choose k : ℝ) * ((k.choose 2).choose m : ℝ) * (2 * d ^ q / (n : ℝ)) ^ m := by
    calc G(Fin n, edgeProb d n).real
          {G : SimpleGraph (Fin n) | HasDenseShallowMinor G r k (8 * (k : ℝ) * d ^ q)}
        ≤ G(Fin n, edgeProb d n).real (⋃ p ∈ nailSets ×ˢ edgeSets, ev p.1 p.2) :=
          measureReal_mono hcover (measure_ne_top _ _)
      _ ≤ ∑ p ∈ nailSets ×ˢ edgeSets, G(Fin n, edgeProb d n).real (ev p.1 p.2) :=
          measureReal_biUnion_finset_le _ _
      _ ≤ ∑ _p ∈ nailSets ×ˢ edgeSets, (2 * d ^ q / (n : ℝ)) ^ m :=
          Finset.sum_le_sum hbound_pair
      _ = ((nailSets ×ˢ edgeSets).card : ℝ) * (2 * d ^ q / (n : ℝ)) ^ m := by
          simp [Finset.sum_const]
      _ = (n.choose k : ℝ) * ((k.choose 2).choose m : ℝ) * (2 * d ^ q / (n : ℝ)) ^ m := by
          rw [hcard_prod]; push_cast; rfl
  have hchoose_nk : (n.choose k : ℝ) ≤ (Real.exp 1 * (n : ℝ) / (k : ℝ)) ^ k :=
    choose_le_exp_pow hk
  have hk2_le : ((k.choose 2 : ℕ) : ℝ) ≤ (k : ℝ) ^ 2 / 2 := by
    rw [Nat.choose_two_right]
    have hmul : 2 * (k * (k - 1) / 2) ≤ k * k := by
      calc 2 * (k * (k - 1) / 2) ≤ k * (k - 1) := Nat.mul_div_le _ 2
        _ ≤ k * k := Nat.mul_le_mul_left k (Nat.sub_le k 1)
    have hmul' : (2 : ℝ) * ((k * (k - 1) / 2 : ℕ) : ℝ) ≤ (k : ℝ) ^ 2 := by
      have := (Nat.cast_le (α := ℝ)).mpr hmul
      simpa [sq] using this
    linarith
  have hchoose_km : ((k.choose 2).choose m : ℝ) * (2 * d ^ q / (n : ℝ)) ^ m ≤
      (Real.exp 1 * (k : ℝ) / (8 * (n : ℝ))) ^ m := by
    have h1 := choose_le_exp_pow (a := k.choose 2) hm_pos
    have h2 : (Real.exp 1 * ((k.choose 2 : ℕ) : ℝ) / (m : ℝ)) * (2 * d ^ q / (n : ℝ)) ≤
        Real.exp 1 * (k : ℝ) / (8 * (n : ℝ)) := by
      have hm_pos' : (0 : ℝ) < m := Nat.cast_pos.mpr hm_pos
      have hn_pos' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
      have hk_pos' : (0 : ℝ) < k := Nat.cast_pos.mpr hk
      have hdq_pos : (0 : ℝ) < d ^ q := pow_pos (by linarith) q
      calc (Real.exp 1 * ((k.choose 2 : ℕ) : ℝ) / (m : ℝ)) * (2 * d ^ q / (n : ℝ))
          ≤ (Real.exp 1 * ((k : ℝ) ^ 2 / 2) / (m : ℝ)) * (2 * d ^ q / (n : ℝ)) := by gcongr
        _ = (Real.exp 1 * (k : ℝ) ^ 2 * d ^ q) / ((m : ℝ) * (n : ℝ)) := by ring
        _ ≤ (Real.exp 1 * (k : ℝ) ^ 2 * d ^ q) / ((8 * (k : ℝ) * d ^ q) * (n : ℝ)) := by gcongr
        _ = Real.exp 1 * (k : ℝ) / (8 * (n : ℝ)) := by
            field_simp [hk_pos'.ne', hdq_pos.ne', hn_pos'.ne']
    calc ((k.choose 2).choose m : ℝ) * (2 * d ^ q / (n : ℝ)) ^ m
        ≤ (Real.exp 1 * ((k.choose 2 : ℕ) : ℝ) / (m : ℝ)) ^ m * (2 * d ^ q / (n : ℝ)) ^ m :=
          mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = ((Real.exp 1 * ((k.choose 2 : ℕ) : ℝ) / (m : ℝ)) * (2 * d ^ q / (n : ℝ))) ^ m :=
          (mul_pow _ _ m).symm
      _ ≤ (Real.exp 1 * (k : ℝ) / (8 * (n : ℝ))) ^ m :=
          pow_le_pow_left₀ (by positivity) h2 m
  have hm_ge_32k : 32 * k ≤ m := by
    have hdq : (16 : ℝ) ≤ d ^ q := by
      calc (16 : ℝ) = 16 ^ 1 := by norm_num
        _ ≤ d ^ 1 := by simpa using hd
        _ ≤ d ^ q := pow_le_pow_right₀ (by linarith) (by omega)
    have h32 : (32 * k : ℝ) ≤ 8 * (k : ℝ) * d ^ q := by nlinarith
    have h32' : ((32 * k : ℕ) : ℝ) ≤ (m : ℝ) := by
      push_cast; exact h32.trans hm_ge
    exact_mod_cast h32'
  have hbase_le_one : Real.exp 1 * (k : ℝ) / (8 * (n : ℝ)) ≤ 1 := by
    have he : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    have hkn' : (k : ℝ) ≤ n := Nat.cast_le.mpr hkn
    have hn_pos' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    rw [div_le_one (by positivity)]
    nlinarith
  have hpow_32 : (Real.exp 1 * (k : ℝ) / (8 * (n : ℝ))) ^ m ≤
      (Real.exp 1 * (k : ℝ) / (8 * (n : ℝ))) ^ (32 * k) :=
    pow_le_pow_of_le_one (by positivity) hbase_le_one hm_ge_32k
  have hprod_bound : G(Fin n, edgeProb d n).real
      {G : SimpleGraph (Fin n) | HasDenseShallowMinor G r k (8 * (k : ℝ) * d ^ q)} ≤
      (Real.exp 1 ^ 33 / (8 : ℝ) ^ 32 * ((k : ℝ) / (n : ℝ)) ^ 31) ^ k := by
    have hk_pos' : (0 : ℝ) < k := Nat.cast_pos.mpr hk
    have hn_pos' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hcomb2 : (Real.exp 1 * (n : ℝ) / (k : ℝ)) ^ k *
        (Real.exp 1 * (k : ℝ) / (8 * (n : ℝ))) ^ (32 * k) =
        (Real.exp 1 ^ 33 / (8 : ℝ) ^ 32 * ((k : ℝ) / (n : ℝ)) ^ 31) ^ k := by
      rw [pow_mul (Real.exp 1 * (k : ℝ) / (8 * (n : ℝ))) 32 k, ← mul_pow]
      congr 1
      field_simp [hk_pos'.ne', hn_pos'.ne']
    calc G(Fin n, edgeProb d n).real
          {G : SimpleGraph (Fin n) | HasDenseShallowMinor G r k (8 * (k : ℝ) * d ^ q)}
        ≤ (n.choose k : ℝ) * (((k.choose 2).choose m : ℝ) * (2 * d ^ q / (n : ℝ)) ^ m) := by
          simpa [mul_assoc] using hprob_comb
      _ ≤ (Real.exp 1 * (n : ℝ) / (k : ℝ)) ^ k *
            (Real.exp 1 * (k : ℝ) / (8 * (n : ℝ))) ^ (32 * k) :=
          mul_le_mul hchoose_nk (hchoose_km.trans hpow_32) (by positivity) (by positivity)
      _ = (Real.exp 1 ^ 33 / (8 : ℝ) ^ 32 * ((k : ℝ) / (n : ℝ)) ^ 31) ^ k := hcomb2
  have hc_lt : Real.exp 1 ^ 33 / (8 : ℝ) ^ 32 < 1 / 2 := exp_33_div_8_32_lt_half
  have hn_pos' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  by_cases hregime : (k : ℝ) ≤ (n : ℝ) ^ ((2 : ℝ) / 3)
  · refine hprod_bound.trans (le_trans ?_ (le_max_left _ _))
    have hkn_rpow : (k : ℝ) / (n : ℝ) ≤ (n : ℝ) ^ (-(1 : ℝ) / 3) := by
      calc (k : ℝ) / (n : ℝ) ≤ (n : ℝ) ^ ((2 : ℝ) / 3) / (n : ℝ) :=
            div_le_div_of_nonneg_right hregime hn_pos'.le
        _ = (n : ℝ) ^ ((2 : ℝ) / 3) / (n : ℝ) ^ (1 : ℝ) := by rw [Real.rpow_one]
        _ = (n : ℝ) ^ ((2 : ℝ) / 3 - 1) := (Real.rpow_sub hn_pos' _ _).symm
        _ = (n : ℝ) ^ (-(1 : ℝ) / 3) := by norm_num
    have h31 : ((k : ℝ) / (n : ℝ)) ^ 31 ≤ (n : ℝ) ^ (-(2 : ℝ)) := by
      have hn1 : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
      calc ((k : ℝ) / (n : ℝ)) ^ 31
          ≤ ((n : ℝ) ^ (-(1 : ℝ) / 3)) ^ (31 : ℕ) :=
            pow_le_pow_left₀ (by positivity) hkn_rpow 31
        _ = (n : ℝ) ^ ((-(1 : ℝ) / 3) * (31 : ℕ)) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos'.le]
        _ ≤ (n : ℝ) ^ (-(2 : ℝ)) :=
            Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num)
    have hbase : Real.exp 1 ^ 33 / (8 : ℝ) ^ 32 * ((k : ℝ) / (n : ℝ)) ^ 31 ≤
        (n : ℝ) ^ (-(2 : ℝ)) := by
      calc Real.exp 1 ^ 33 / (8 : ℝ) ^ 32 * ((k : ℝ) / (n : ℝ)) ^ 31
          ≤ 1 * (n : ℝ) ^ (-(2 : ℝ)) :=
            mul_le_mul (by linarith) h31 (by positivity) (by norm_num)
        _ = (n : ℝ) ^ (-(2 : ℝ)) := one_mul _
    calc (Real.exp 1 ^ 33 / (8 : ℝ) ^ 32 * ((k : ℝ) / (n : ℝ)) ^ 31) ^ k
        ≤ ((n : ℝ) ^ (-(2 : ℝ))) ^ k := pow_le_pow_left₀ (by positivity) hbase k
      _ = (n : ℝ) ^ (-(2 * (k : ℝ))) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos'.le]; ring_nf
  · push Not at hregime
    refine hprod_bound.trans (le_trans ?_ (le_max_right _ _))
    have hkn1 : (k : ℝ) / (n : ℝ) ≤ 1 := (div_le_one hn_pos').mpr (Nat.cast_le.mpr hkn)
    have hbase : Real.exp 1 ^ 33 / (8 : ℝ) ^ 32 * ((k : ℝ) / (n : ℝ)) ^ 31 ≤ 1 / 2 := by
      calc Real.exp 1 ^ 33 / (8 : ℝ) ^ 32 * ((k : ℝ) / (n : ℝ)) ^ 31
          ≤ (1 / 2) * 1 :=
            mul_le_mul hc_lt.le (pow_le_one₀ (by positivity) hkn1) (by positivity) (by norm_num)
        _ = 1 / 2 := mul_one _
    calc (Real.exp 1 ^ 33 / (8 : ℝ) ^ 32 * ((k : ℝ) / (n : ℝ)) ^ 31) ^ k
        ≤ (1 / 2 : ℝ) ^ k := pow_le_pow_left₀ (by positivity) hbase k
      _ = (2 : ℝ) ^ (-(k : ℝ)) := by
          rw [one_div, inv_pow, ← Real.rpow_natCast, ← Real.rpow_neg (by norm_num)]
      _ ≤ (2 : ℝ) ^ (-((n : ℝ) ^ ((2 : ℝ) / 3))) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (neg_le_neg hregime.le)

/-- **Theorem 1 (`\label{thm:bounded_exp}`, `main.tex:360-361`, case `d < 16`)**:
For `d < 16`, `r ≥ 0`, and `k ≥ 0`, the probability that `G(n, d/n)` contains
an `r`-shallow topological minor of size `k` and at least `8 * k * 16 ^ (2 * r + 1)` edges
is at most `max ((n : ℝ) ^ (-(2 * k : ℝ))) ((2 : ℝ) ^ (-((n : ℝ) ^ ((2 : ℝ) / 3))))`. -/
theorem thm_bounded_exp_prob_lt16 {n r k : ℕ} {d : ℝ} (hd16 : d < 16) :
    G(Fin n, edgeProb d n).real
      {G : SimpleGraph (Fin n) |
        HasDenseShallowMinor G r k (8 * (k : ℝ) * (16 : ℝ) ^ (2 * r + 1))} ≤
      max ((n : ℝ) ^ (-(2 * (k : ℝ)))) ((2 : ℝ) ^ (-((n : ℝ) ^ ((2 : ℝ) / 3)))) := by
  by_cases hn16 : 16 ≤ n
  · have hmono := binomialRandom_real_mono_p (V := Fin n)
      (A := {G : SimpleGraph (Fin n) |
        HasDenseShallowMinor G r k (8 * (k : ℝ) * (16 : ℝ) ^ (2 * r + 1))})
      (edgeProb_mono hd16.le n) (fun _ _ hle h ↦ hasDenseShallowMinor_mono hle h)
    exact hmono.trans (thm_bounded_exp_prob_ge16 le_rfl (by exact_mod_cast hn16))
  · classical
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · have h1 : (1 : ℝ) ≤ (n : ℝ) ^ (-(2 * ((0 : ℕ) : ℝ))) := by simp
      exact (binomialRandom_real_le_one (edgeProb d n) _).trans (h1.trans (le_max_left _ _))
    · have hempty : {G : SimpleGraph (Fin n) |
          HasDenseShallowMinor G r k (8 * (k : ℝ) * (16 : ℝ) ^ (2 * r + 1))} = ∅ := by
        ext G
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        rintro ⟨H, hHG, hcard⟩
        have hk_le : k ≤ n := by simpa using hHG.card_le
        have h16 : (16 : ℝ) ≤ (16 : ℝ) ^ (2 * r + 1) := by
          calc (16 : ℝ) = 16 ^ 1 := by norm_num
            _ ≤ 16 ^ (2 * r + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
        have hle : H.edgeFinset.card ≤ k.choose 2 := by
          simpa using H.card_edgeFinset_le_card_choose_two
        have hk2 : k.choose 2 < k * 16 := by
          rw [Nat.choose_two_right]
          have : k - 1 < 16 := by omega
          calc k * (k - 1) / 2 ≤ k * (k - 1) := Nat.div_le_self _ 2
            _ < k * 16 := Nat.mul_lt_mul_of_pos_left this hk
        have hcast : ((H.edgeFinset.card : ℕ) : ℝ) < (k : ℝ) * 16 := by
          exact_mod_cast lt_of_le_of_lt hle hk2
        have h8 : (k : ℝ) * 16 ≤ 8 * (k : ℝ) * (16 : ℝ) ^ (2 * r + 1) := by
          have hk0 : (0 : ℝ) < k := Nat.cast_pos.mpr hk
          nlinarith
        linarith
      rw [hempty, measureReal_empty]
      exact le_trans (by positivity) (le_max_right _ _)

private lemma tendsto_sq_mul_two_rpow_neg_two_thirds :
    Tendsto (fun n : ℕ ↦ ((n : ℝ) ^ 2) * (2 : ℝ) ^ (-((n : ℝ) ^ ((2 : ℝ) / 3))))
      atTop (nhds 0) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlim : Tendsto (fun x : ℝ ↦ x ^ 3 * Real.exp (-(Real.log 2 * x))) atTop (nhds 0) := by
    have h1 := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 3
    have h2 : Tendsto (fun x : ℝ ↦ Real.log 2 * x) atTop atTop :=
      Tendsto.const_mul_atTop hlog2 tendsto_id
    have h3 := (h1.comp h2).const_mul ((Real.log 2) ^ 3)⁻¹
    simp only [mul_zero] at h3
    refine h3.congr' (Filter.Eventually.of_forall fun x ↦ ?_)
    simp only [Function.comp_apply]
    rw [mul_pow]
    field_simp [hlog2.ne']
  have hpow : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ ((2 : ℝ) / 3)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 2 / 3)).comp tendsto_natCast_atTop_atTop
  have hcomp := hlim.comp hpow
  refine hcomp.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  simp only [Function.comp_apply]
  have hcube : ((n : ℝ) ^ ((2 : ℝ) / 3)) ^ (3 : ℕ) = (n : ℝ) ^ (2 : ℕ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le,
      show (2 : ℝ) / 3 * (3 : ℕ) = (2 : ℕ) by norm_num, Real.rpow_natCast]
  rw [hcube]
  congr 1
  rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
  ring_nf

/-- **Theorem 1 (`\label{thm:bounded_exp}`, `main.tex:355-362`, a.a.s. bounded expansion)**:
For every constant `d`, there exists a deterministic graph class `𝒞` of bounded expansion
such that `G(n, d/n)` belongs to `𝒞` asymptotically almost surely as `n → ∞`. -/
theorem thm_bounded_exp_aas (d : ℝ) :
    ∃ 𝒞 : ∀ ⦃V : Type⦄, SimpleGraph V → Prop,
      HasBoundedExpansion 𝒞 ∧
      Tendsto (fun n : ℕ ↦ G(Fin n, edgeProb d n).real {G : SimpleGraph (Fin n) | 𝒞 G})
        atTop (nhds 1) := by
  classical
  let D : ℝ := max d 16
  have hD16 : 16 ≤ D := le_max_right d 16
  have hdD : d ≤ D := le_max_left d 16
  let fNN : ℕ → ℝ≥0 := fun r ↦ ⟨8 * D ^ (2 * r + 1), by positivity⟩
  let 𝒞 : ∀ ⦃V : Type⦄, SimpleGraph V → Prop :=
    fun ⦃V⦄ G ↦ ∀ r : ℕ, topGrad r G ≤ (fNN r : ℝ≥0∞)
  refine ⟨𝒞, hasBoundedExpansion_iff_forall_le.mpr ⟨fNN, fun r _ _ G hG ↦ hG r⟩, ?_⟩
  have hfail : Tendsto
      (fun n : ℕ ↦ G(Fin n, edgeProb d n).real {G : SimpleGraph (Fin n) | ¬ 𝒞 G})
      atTop (nhds 0) := by
    have hupper : ∀ᶠ n : ℕ in atTop,
        G(Fin n, edgeProb d n).real {G : SimpleGraph (Fin n) | ¬ 𝒞 G} ≤
          (1 : ℝ) / ((n : ℝ) ^ 2) + ((n : ℝ) ^ 2) * (2 : ℝ) ^ (-((n : ℝ) ^ ((2 : ℝ) / 3))) := by
      filter_upwards [Filter.eventually_ge_atTop (max 2 (Nat.ceil D))] with n hn
      have hn2 : 2 ≤ n := le_trans (le_max_left _ _) hn
      have hnD : D ≤ n :=
        le_trans (Nat.le_ceil D) (Nat.cast_le.mpr (le_trans (le_max_right _ _) hn))
      have hdn : d ≤ n := hdD.trans hnD
      have hsub : {G : SimpleGraph (Fin n) | ¬ 𝒞 G} ⊆
          ⋃ p ∈ Finset.range n ×ˢ Finset.Icc 2 n,
            {G : SimpleGraph (Fin n) |
              HasDenseShallowMinor G p.1 p.2 (8 * (p.2 : ℝ) * D ^ (2 * p.1 + 1))} := by
        intro G hG
        simp only [Set.mem_ofPred_eq, 𝒞, not_forall] at hG
        obtain ⟨r, hr⟩ := hG
        have hex : ∃ (k : ℕ) (_ : 0 < k) (H : SimpleGraph (Fin k)),
            IsShallowTopologicalMinor r H G ∧
            (fNN r : ℝ) * k < ((H.edgeFinset.card : ℕ) : ℝ) := by
          by_contra hno
          push Not at hno
          exact hr (topGrad_le_of_forall_edgeFinset_le hno)
        obtain ⟨k, hk, H, hHG, hgt⟩ := hex
        have hk_le_n : k ≤ n := by simpa using hHG.card_le
        have hcard_le : H.edgeFinset.card ≤ k.choose 2 := by
          simpa using H.card_edgeFinset_le_card_choose_two
        have hk2 : 2 ≤ k := by
          by_contra hk1
          have : k = 1 := by omega
          subst this
          have hzero : H.edgeFinset.card = 0 := by
            have : (1 : ℕ).choose 2 = 0 := by decide
            omega
          have hfpos : 0 ≤ (fNN r : ℝ) * (1 : ℕ) := by positivity
          rw [hzero, Nat.cast_zero] at hgt
          linarith
        have hr_lt_n : r < n := by
          have hr_pow : (r + 1 : ℝ) ≤ D ^ (2 * r + 1) := by
            have h2r : r + 1 ≤ 2 ^ (2 * r + 1) := by
              have := Nat.lt_two_pow_self (n := 2 * r + 1)
              omega
            calc (r + 1 : ℝ) ≤ ((2 ^ (2 * r + 1) : ℕ) : ℝ) := by exact_mod_cast h2r
              _ = (2 : ℝ) ^ (2 * r + 1) := by push_cast; rfl
              _ ≤ D ^ (2 * r + 1) := pow_le_pow_left₀ (by norm_num) (by linarith) _
          have hedge_lt : ((H.edgeFinset.card : ℕ) : ℝ) ≤ (k : ℝ) * (n : ℝ) := by
            have h1 : H.edgeFinset.card ≤ k * n := by
              calc H.edgeFinset.card ≤ k.choose 2 := hcard_le
                _ = k * (k - 1) / 2 := Nat.choose_two_right k
                _ ≤ k * (k - 1) := Nat.div_le_self _ 2
                _ ≤ k * n := Nat.mul_le_mul_left k (by omega)
            exact_mod_cast h1
          have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
          have hf_eq : (fNN r : ℝ) = 8 * D ^ (2 * r + 1) := rfl
          have h8r : 8 * (r + 1 : ℝ) * (k : ℝ) < (k : ℝ) * (n : ℝ) := by
            rw [hf_eq] at hgt
            nlinarith
          have hlt_real : (r + 1 : ℝ) < (n : ℝ) := by nlinarith
          have hlt_nat : r + 1 < n := by exact_mod_cast hlt_real
          omega
        refine Set.mem_biUnion (x := (r, k)) (Finset.mem_product.mpr
          ⟨Finset.mem_range.mpr hr_lt_n, Finset.mem_Icc.mpr ⟨hk2, hk_le_n⟩⟩) ?_
        refine ⟨H, hHG, ?_⟩
        have hf_eq : (fNN r : ℝ) = 8 * D ^ (2 * r + 1) := rfl
        rw [hf_eq] at hgt
        linarith
      have hterm : ∀ p ∈ Finset.range n ×ˢ Finset.Icc 2 n,
          G(Fin n, edgeProb d n).real
            {G : SimpleGraph (Fin n) |
              HasDenseShallowMinor G p.1 p.2 (8 * (p.2 : ℝ) * D ^ (2 * p.1 + 1))} ≤
            (n : ℝ) ^ (-(4 : ℝ)) + (2 : ℝ) ^ (-((n : ℝ) ^ ((2 : ℝ) / 3))) := by
        intro ⟨r, k⟩ hp
        have hk2 : 2 ≤ k := (Finset.mem_Icc.mp (Finset.mem_product.mp hp).2).1
        have hprob : G(Fin n, edgeProb d n).real
            {G : SimpleGraph (Fin n) |
              HasDenseShallowMinor G r k (8 * (k : ℝ) * D ^ (2 * r + 1))} ≤
            max ((n : ℝ) ^ (-(2 * (k : ℝ)))) ((2 : ℝ) ^ (-((n : ℝ) ^ ((2 : ℝ) / 3)))) := by
          by_cases hd16 : 16 ≤ d
          · have hDeq : D = d := max_eq_left hd16
            rw [hDeq]
            exact thm_bounded_exp_prob_ge16 hd16 hdn
          · push Not at hd16
            have hDeq : D = 16 := max_eq_right hd16.le
            rw [hDeq]
            exact thm_bounded_exp_prob_lt16 hd16
        have hnk4 : (n : ℝ) ^ (-(2 * (k : ℝ))) ≤ (n : ℝ) ^ (-(4 : ℝ)) := by
          have hn1 : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr (by omega)
          have hk2' : (2 : ℝ) ≤ k := Nat.cast_le.mpr hk2
          exact Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)
        have hmax_le : max ((n : ℝ) ^ (-(2 * (k : ℝ))))
            ((2 : ℝ) ^ (-((n : ℝ) ^ ((2 : ℝ) / 3)))) ≤
            (n : ℝ) ^ (-(4 : ℝ)) + (2 : ℝ) ^ (-((n : ℝ) ^ ((2 : ℝ) / 3))) :=
          max_le (le_add_of_le_of_nonneg hnk4 (by positivity))
            (le_add_of_nonneg_of_le (by positivity) le_rfl)
        exact hprob.trans hmax_le
      have hcard_le : ((Finset.range n ×ˢ Finset.Icc 2 n).card : ℝ) ≤ (n : ℝ) ^ 2 := by
        rw [Finset.card_product, Finset.card_range, Nat.card_Icc]
        have h1 : n * (n + 1 - 2) ≤ n * n := Nat.mul_le_mul_left n (by omega)
        have := (Nat.cast_le (α := ℝ)).mpr h1
        simpa [sq] using this
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
      calc G(Fin n, edgeProb d n).real {G : SimpleGraph (Fin n) | ¬ 𝒞 G}
          ≤ G(Fin n, edgeProb d n).real (⋃ p ∈ Finset.range n ×ˢ Finset.Icc 2 n,
              {G : SimpleGraph (Fin n) |
                HasDenseShallowMinor G p.1 p.2 (8 * (p.2 : ℝ) * D ^ (2 * p.1 + 1))}) :=
            measureReal_mono hsub (measure_ne_top _ _)
        _ ≤ ∑ p ∈ Finset.range n ×ˢ Finset.Icc 2 n,
              G(Fin n, edgeProb d n).real
                {G : SimpleGraph (Fin n) |
                  HasDenseShallowMinor G p.1 p.2 (8 * (p.2 : ℝ) * D ^ (2 * p.1 + 1))} :=
            measureReal_biUnion_finset_le _ _
        _ ≤ ∑ _p ∈ Finset.range n ×ˢ Finset.Icc 2 n,
              ((n : ℝ) ^ (-(4 : ℝ)) + (2 : ℝ) ^ (-((n : ℝ) ^ ((2 : ℝ) / 3)))) :=
            Finset.sum_le_sum hterm
        _ = ((Finset.range n ×ˢ Finset.Icc 2 n).card : ℝ) *
              ((n : ℝ) ^ (-(4 : ℝ)) + (2 : ℝ) ^ (-((n : ℝ) ^ ((2 : ℝ) / 3)))) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (n : ℝ) ^ 2 * ((n : ℝ) ^ (-(4 : ℝ)) + (2 : ℝ) ^ (-((n : ℝ) ^ ((2 : ℝ) / 3)))) :=
            mul_le_mul_of_nonneg_right hcard_le (by positivity)
        _ = (1 : ℝ) / ((n : ℝ) ^ 2) + ((n : ℝ) ^ 2) * (2 : ℝ) ^ (-((n : ℝ) ^ ((2 : ℝ) / 3))) := by
            rw [mul_add]
            congr 1
            rw [show (-(4 : ℝ)) = (-4 : ℤ) by norm_num, Real.rpow_intCast, zpow_neg]
            field_simp [hn_pos.ne']
    have hlim_rhs : Tendsto
        (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) ^ 2) +
          ((n : ℝ) ^ 2) * (2 : ℝ) ^ (-((n : ℝ) ^ ((2 : ℝ) / 3))))
        atTop (nhds 0) := by
      have h1 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) ^ 2)) atTop (nhds 0) :=
        tendsto_const_nhds.div_atTop
          ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp tendsto_natCast_atTop_atTop)
      simpa using h1.add tendsto_sq_mul_two_rpow_neg_two_thirds
    exact squeeze_zero' (Filter.Eventually.of_forall fun n ↦ measureReal_nonneg) hupper hlim_rhs
  have heq : ∀ n : ℕ,
      G(Fin n, edgeProb d n).real {G : SimpleGraph (Fin n) | 𝒞 G} =
        1 - G(Fin n, edgeProb d n).real {G : SimpleGraph (Fin n) | ¬ 𝒞 G} := by
    intro n
    have hcompl : {G : SimpleGraph (Fin n) | 𝒞 G} = {G : SimpleGraph (Fin n) | ¬ 𝒞 G}ᶜ := by
      ext G; simp
    rw [hcompl, binomialRandom_real_compl]
  simp_rw [heq]
  simpa using tendsto_const_nhds.sub hfail

end TheoremBoundedExp

end Papers.arxiv_1709_09152
