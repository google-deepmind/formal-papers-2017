module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel R. Figueiredo, Giulio Iacobelli,
   Roberto I. Oliveira, Bruce Reed, Rodrigo Ribeiro, "Building your path to escape from home",
   arXiv:1709.10506, https://arxiv.org/abs/1709.10506. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_1709_10506.LoopProcessBounds
public import Papers.arxiv_1709_10506.Model

import PaperLib.Combinatorics.GraphMinor.TreeAttachment
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.Sum

/-!
# Backbone Transformation, Hitting-Time Coupling, and Return Lower Bounds

Formalizes (under standard Lean axioms) Section 4.2 of Figueiredo, Iacobelli, Oliveira, Reed,
and Ribeiro (`arXiv:1709.10506`): the BGRW vertex hitting time `etaHit` (`η_y`), the backbone
graph transformation `backboneTransform` (`\mathcal{B}(T, y, x)`), exact step-by-step hitting-time
domination between the BGRW and the loop process, Proposition 4.14 (`\label{prop:coupling}`,
almost-sure coupling `η^loop_0 ≤ η_y`), and Corollary 4.2 (`\label{cor:etaybound}`, stretched
exponential `e^{√ℓ}` hitting-time bound for all `s₀` and `y ∈ s₀.verts` with `dist ≥ 1`,
in both uniform `p ∈ [p₀, 1]` and fixed-`p` forms).

## Main declarations
- `etaHit`, `etaHit_le_coe_iff`, `etaHit_lt_top_iff`, `measurable_etaHit`,
  `bgrwStateLaw_etaHit_le_succ`.
- `IsTreePath`, `pathProj`, `pathBackbone`, `geodesicPath`, `backboneTransform`,
  `isBackbone_backboneTransform`, `BGRWState.IsAncestor`, `existsUnique_ancestor_of_le_distNat`.
- `bgrwStateLaw_etaHit_le_loopLaw_etaLoopZero`, `exists_enat_coupling_of_cdf_le`,
  `exists_bgrw_loop_coupling`, `exists_bgrw_loop_coupling_of_isAncestor`.
- `exists_bgrwStateLaw_etaHit_le_exp_sqrt_le_uniform`,
  `exists_bgrwStateLaw_etaHit_le_exp_sqrt_le`,
  `exists_bgrwStateLaw_etaHit_le_exp_sqrt_le_of_isAncestor`.

## Source correspondence
- `loopprocess.tex` (`arXiv:1709.10506`, §4.2, lines 122–187):
  `backboneTransform` (`\label{fig:backbonetransform}`), `etaHit` (line 141), Proposition 4.14
  (`\label{prop:coupling}`), and Corollary 4.2 (`\label{cor:etaybound}`).
-/

public section

namespace Papers.arxiv_1709_10506

open MeasureTheory ProbabilityTheory Set SimpleGraph TauCeti.Probability
open scoped ENNReal NNReal

/-! ### 1. BGRW vertex hitting time `η_y` -/

section HittingTime

/-- First positive hitting time `η_y := inf {n ≥ 1 | X_n = y}` of vertex `y : ℕ` by the BGRW. -/
noncomputable def etaHit (y : ℕ) (ω : ℕ → BGRWState) : ℕ∞ :=
  ⨅ n ∈ {n : ℕ | 1 ≤ n ∧ (ω n).posNat = y}, (n : ℕ∞)

theorem etaHit_def (y : ℕ) (ω : ℕ → BGRWState) :
    etaHit y ω = ⨅ n ∈ {n : ℕ | 1 ≤ n ∧ (ω n).posNat = y}, (n : ℕ∞) := by rfl

@[simp, grind =] theorem etaHit_le_coe_iff {y T : ℕ} {ω : ℕ → BGRWState} :
    etaHit y ω ≤ (T : ℕ∞) ↔ ∃ n : ℕ, 1 ≤ n ∧ n ≤ T ∧ (ω n).posNat = y := by
  rw [etaHit_def]
  refine ⟨fun h ↦ ?_,
    fun ⟨n, hn1, hnT, hny⟩ ↦ (iInf₂_le n ⟨hn1, hny⟩).trans (by exact_mod_cast hnT)⟩
  by_contra! hno
  have hgt : ((T + 1 : ℕ) : ℕ∞) ≤ ⨅ n ∈ {n : ℕ | 1 ≤ n ∧ (ω n).posNat = y}, (n : ℕ∞) :=
    le_iInf₂ fun n hn ↦
      by exact_mod_cast (show T < n by by_contra! hle; exact hno n hn.1 hle hn.2)
  exact Nat.not_succ_le_self T (by exact_mod_cast hgt.trans h)

theorem not_etaHit_le_zero (y : ℕ) (ω : ℕ → BGRWState) : ¬etaHit y ω ≤ 0 := by
  change ¬etaHit y ω ≤ ((0 : ℕ) : ℕ∞)
  rw [etaHit_le_coe_iff]; rintro ⟨n, hn1, hn0, _⟩; omega
@[simp] theorem etaHit_ne_zero (y : ℕ) (ω : ℕ → BGRWState) : etaHit y ω ≠ 0 :=
  fun h ↦ not_etaHit_le_zero y ω h.le

@[simp] theorem one_le_etaHit (y : ℕ) (ω : ℕ → BGRWState) : 1 ≤ etaHit y ω := by
  rw [etaHit_def]; exact le_iInf₂ fun n hn ↦ by exact_mod_cast hn.1

@[simp, grind =] theorem etaHit_lt_top_iff {y : ℕ} {ω : ℕ → BGRWState} :
    etaHit y ω < ⊤ ↔ ∃ n : ℕ, 1 ≤ n ∧ (ω n).posNat = y := by
  cases h : etaHit y ω with
  | top =>
    simp only [lt_self_iff_false, false_iff, not_exists, not_and]; intro n hn1 hny
    exact ENat.natCast_ne_top n (top_le_iff.mp (h ▸ etaHit_le_coe_iff.mpr ⟨n, hn1, le_rfl, hny⟩))
  | coe T =>
    simp only [ENat.natCast_lt_top, true_iff]
    obtain ⟨n, hn1, _, hny⟩ := etaHit_le_coe_iff.mp h.le; exact ⟨n, hn1, hny⟩

theorem etaHit_le_floor_iff {y : ℕ} {ω : ℕ → BGRWState} {x : ℝ} (hx : 0 ≤ x) :
    etaHit y ω ≤ (⌊x⌋₊ : ℕ∞) ↔ ∃ n : ℕ, 1 ≤ n ∧ (n : ℝ) ≤ x ∧ (ω n).posNat = y := by
  rw [etaHit_le_coe_iff]
  exact exists_congr fun _ ↦ and_congr_right fun _ ↦ and_congr_left fun _ ↦ Nat.le_floor_iff hx

theorem etaHit_toENNReal_le_ofReal_iff {y : ℕ} {ω : ℕ → BGRWState} {x : ℝ} (hx : 0 ≤ x) :
    ENat.toENNReal (etaHit y ω) ≤ ENNReal.ofReal x ↔
      ∃ n : ℕ, 1 ≤ n ∧ (n : ℝ) ≤ x ∧ (ω n).posNat = y := by
  rw [← etaHit_le_floor_iff hx]
  cases hη : etaHit y ω with
  | top => simp [ENat.toENNReal_top, ENNReal.ofReal_ne_top]
  | coe m =>
    change (m : ℝ≥0∞) ≤ _ ↔ _
    rw [← ENNReal.ofReal_natCast, ENNReal.ofReal_le_ofReal_iff hx, ← Nat.le_floor_iff hx]
    exact_mod_cast Iff.rfl

theorem measurableSet_etaHit_le_coe (y T : ℕ) :
    MeasurableSet {ω : ℕ → BGRWState | etaHit y ω ≤ (T : ℕ∞)} := by
  rw [show {ω : ℕ → BGRWState | etaHit y ω ≤ (T : ℕ∞)} =
      ⋃ n ∈ Finset.Icc 1 T, {ω | (ω n).posNat = y} by ext ω; simp [etaHit_le_coe_iff, and_assoc]]
  exact Finset.measurableSet_biUnion _ fun n _ ↦
    (measurable_posNat.comp (measurable_pi_apply n)) (measurableSet_singleton y)

@[fun_prop] theorem measurable_etaHit (y : ℕ) : Measurable (etaHit y) :=
  measurable_to_enat_of_le (measurableSet_etaHit_le_coe y)

/-- One-step Bellman equation for `bgrwStateLaw s p {ω | etaHit y ω ≤ (T + 1 : ℕ∞)}`. -/
theorem bgrwStateLaw_etaHit_le_succ (s : BGRWState) (p : ℝ) (y T : ℕ) :
    bgrwStateLaw s p {ω | etaHit y ω ≤ ((T + 1 : ℕ) : ℕ∞)} =
      ∫⁻ s', (if s'.posNat = y then 1 else bgrwStateLaw s' p {ω | etaHit y ω ≤ (T : ℕ∞)})
        ∂bgrwKernel p s := by
  let B : Set (ℕ → BGRWState) := {ω | (ω 0).posNat = y ∨ etaHit y ω ≤ (T : ℕ∞)}
  have hB : MeasurableSet B :=
    ((measurable_posNat.comp (measurable_pi_apply 0)) (measurableSet_singleton y)).union
      (measurableSet_etaHit_le_coe y T)
  have hpre : {ω : ℕ → BGRWState | etaHit y ω ≤ ((T + 1 : ℕ) : ℕ∞)} =
      (fun ω k ↦ ω (1 + k)) ⁻¹' B := by
    ext ω; simp only [mem_ofPred_eq, etaHit_le_coe_iff, mem_preimage, B, add_zero]
    refine ⟨fun ⟨n, hn1, hnT, hny⟩ ↦ ?_, fun h ↦ h.elim (fun h1 ↦ ⟨1, le_rfl, by omega, h1⟩)
      fun ⟨u, hu1, huT, huy⟩ ↦ ⟨1 + u, by omega, by omega, huy⟩⟩
    rcases eq_or_lt_of_le hn1 with rfl | _
    · exact Or.inl hny
    · exact Or.inr ⟨n - 1, by omega, by omega, by rwa [show 1 + (n - 1) = n by omega]⟩
  rw [hpre, bgrwStateLaw_shift_one s p hB]; refine lintegral_congr fun s' ↦ ?_
  by_cases hsy : s'.posNat = y
  · rw [ite_eq_left hsy]
    have hc : bgrwStateLaw s' p Bᶜ = 0 := ae_iff.mp <| by
      filter_upwards [bgrwStateLaw_ae_zero s' p] with ω h0; exact Or.inl (h0 ▸ hsy)
    rw [← compl_compl B, measure_compl hB.compl (measure_ne_top _ _), hc, tsub_zero, measure_univ]
  · rw [ite_eq_right hsy]; refine measure_congr ?_
    filter_upwards [bgrwStateLaw_ae_zero s' p] with ω h0
    simp only [B, mem_ofPred_eq, h0, hsy, false_or]

end HittingTime

/-! ### 2. Induced tree paths, nearest-point projection, and `backboneTransform` -/

section BackboneTransform

/-- An injective simple path `v : Fin (ℓ + 1) → ℕ` of length `ℓ` inside `s : BGRWState`. -/
structure IsTreePath {ℓ : ℕ} (s : BGRWState) (v : Fin (ℓ + 1) → ℕ) : Prop where
  /-- Every path vertex lies in `s.verts`. -/
  mem : ∀ j : Fin (ℓ + 1), v j ∈ s.verts
  /-- Path vertices are pairwise distinct. -/
  inj : Function.Injective v
  /-- Consecutive path vertices are adjacent in `s`. -/
  adj : ∀ j : Fin ℓ, s.adjNat (v j.castSucc) (v j.succ)

theorem IsTreePath.jumpTo {ℓ : ℕ} {s : BGRWState} {v : Fin (ℓ + 1) → ℕ}
    (hv : IsTreePath s v) (z : ℕ) : IsTreePath (s.jumpTo z) v :=
  ⟨fun j ↦ by simp [hv.mem j], hv.inj, fun j ↦ by simp [hv.adj j]⟩

theorem IsTreePath.addLeafAtPos {ℓ : ℕ} {s : BGRWState} {v : Fin (ℓ + 1) → ℕ}
    (hv : IsTreePath s v) : IsTreePath s.addLeafAtPos v :=
  ⟨fun j ↦ s.verts_addLeafAtPos ▸ mem_insert_of_mem _ (hv.mem j), hv.inj,
    fun j ↦ (s.adjNat_addLeafAtPos _ _).mpr (Or.inl (hv.adj j))⟩

private lemma bgrw_bridge_mem_and_dist {s : BGRWState} {a b u : ℕ} (hab : s.adjNat a b)
    (hu : u ∈ s.verts) :
    let va : s.verts := ⟨a, s.adjNat_mem_left hab⟩
    let vb : s.verts := ⟨b, s.adjNat_mem_right hab⟩
    let vu : s.verts := ⟨u, hu⟩
    (vu ∈ s.graph.bridgeReachSet va vb ∧ s.distNat u b = s.distNat u a + 1) ∨
      (vu ∈ s.graph.bridgeReachSet vb va ∧ s.distNat u a = s.distNat u b + 1) := by
  intro va vb vu
  have hadj : s.graph.Adj va vb := (s.adjNat_coe va vb).mp hab
  have hbr := s.isTree.isBridge_of_adj hadj
  rcases s.isTree.connected.preconnected.mem_bridgeReachSet_or_swap va vb vu with hua | hub
  · left; refine ⟨hua, ?_⟩
    have hd := hbr.dist_eq_add_one_add_of_adj hadj hua (s.graph.self_mem_bridgeReachSet vb va)
    rw [SimpleGraph.dist_self, add_zero] at hd
    rwa [s.distNat_of_mem hu vb.2, s.distNat_of_mem hu va.2]
  · right; refine ⟨hub, ?_⟩
    have hbr' : s.graph.IsBridge s(vb, va) := Sym2.eq_swap ▸ hbr
    have hd := hbr'.dist_eq_add_one_add_of_adj hadj.symm hub (s.graph.self_mem_bridgeReachSet va vb)
    rw [SimpleGraph.dist_self, add_zero] at hd
    rwa [s.distNat_of_mem hu va.2, s.distNat_of_mem hu vb.2]

private lemma bgrw_not_dist_peak {s : BGRWState} {a b c u : ℕ} (hab : s.adjNat a b)
    (hbc : s.adjNat b c) (hac : a ≠ c) (hu : u ∈ s.verts) :
    ¬(s.distNat u b = s.distNat u a + 1 ∧ s.distNat u b = s.distNat u c + 1) := by
  rintro ⟨h1, h2⟩
  let va : s.verts := ⟨a, s.adjNat_mem_left hab⟩
  let vb : s.verts := ⟨b, s.adjNat_mem_right hab⟩
  let vc : s.verts := ⟨c, s.adjNat_mem_right hbc⟩
  let vu : s.verts := ⟨u, hu⟩
  have hadj_ab : s.graph.Adj va vb := (s.adjNat_coe va vb).mp hab
  have hadj_bc : s.graph.Adj vb vc := (s.adjNat_coe vb vc).mp hbc
  have hbr := s.isTree.isBridge_of_adj hadj_ab
  have hua : vu ∈ s.graph.bridgeReachSet va vb :=
    (bgrw_bridge_mem_and_dist hab hu).elim And.left (fun ⟨_, hd⟩ ↦ by omega)
  have hsym_ne : s(vb, vc) ≠ s(va, vb) := by
    rw [ne_eq, Sym2.eq_iff, not_or]
    exact ⟨fun ⟨hba, _⟩ ↦ s.adjNat_ne hab (congrArg Subtype.val hba).symm,
      fun ⟨_, hca⟩ ↦ hac (congrArg Subtype.val hca).symm⟩
  have hvc_not : vc ∉ s.graph.bridgeReachSet va vb := fun hvc ↦
    hbr.notMem_bridgeReachSet ((hadj_bc.mem_bridgeReachSet_iff hsym_ne).mpr hvc)
  have hvc_in : vc ∈ s.graph.bridgeReachSet vb va :=
    (s.isTree.connected.preconnected.mem_bridgeReachSet_swap_iff_notMem hbr vc).mpr hvc_not
  have hd := hbr.dist_eq_add_one_add_of_adj hadj_ab hua hvc_in
  have hbc1 : s.graph.dist vb vc = 1 :=
    s.distNat_of_mem vb.2 vc.2 ▸ s.distNat_eq_one_iff_adjNat.mpr hbc
  rw [← s.distNat_of_mem hu vc.2, ← s.distNat_of_mem hu va.2, hbc1] at hd
  dsimp only [va, vc] at hd; omega

private lemma exists_proj_of_isTreePath {ℓ : ℕ} {s : BGRWState} {v : Fin (ℓ + 1) → ℕ}
    (hv : IsTreePath s v) {u : ℕ} (hu : u ∈ s.verts) :
    ∃ i : Fin (ℓ + 1), ∀ j : Fin (ℓ + 1),
      s.distNat u (v j) = s.distNat u (v i) + max (i.1 - j.1) (j.1 - i.1) := by
  obtain ⟨i, _, hmin⟩ := (Finset.univ : Finset (Fin (ℓ + 1))).exists_min_image
    (fun j ↦ s.distNat u (v j)) Finset.univ_nonempty
  have hright : ∀ k : ℕ, ∀ _ : i.1 + k ≤ ℓ,
      s.distNat u (v ⟨i.1 + k, by omega⟩) = s.distNat u (v i) + k := by
    intro k; induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro hk; rcases k with _ | _ | k'
      · simp
      · have hadj : s.adjNat (v i) (v ⟨i.1 + 1, by omega⟩) := hv.adj ⟨i.1, by omega⟩
        have hle := hmin ⟨i.1 + 1, by omega⟩ (Finset.mem_univ _)
        rcases bgrw_bridge_mem_and_dist hadj hu with ⟨_, hd⟩ | ⟨_, hd⟩ <;> omega
      · let a : Fin (ℓ + 1) := ⟨i.1 + k', by omega⟩
        let b : Fin (ℓ + 1) := ⟨i.1 + (k' + 1), by omega⟩
        let c : Fin (ℓ + 1) := ⟨i.1 + (k' + 1 + 1), by omega⟩
        have ih0 : s.distNat u (v a) = s.distNat u (v i) + k' := ih k' (by omega) (by omega)
        have ih1 : s.distNat u (v b) = s.distNat u (v i) + (k' + 1) :=
          ih (k' + 1) (by omega) (by omega)
        have hc : (⟨i.1 + (k' + 1 + 1), _⟩ : Fin (ℓ + 1)) = c := rfl
        rw [hc]
        have hab : s.adjNat (v a) (v b) := hv.adj ⟨i.1 + k', by omega⟩
        have hbc : s.adjNat (v b) (v c) := hv.adj ⟨i.1 + (k' + 1), by omega⟩
        have hac : v a ≠ v c := fun heq ↦ by
          have := congrArg Fin.val (hv.inj heq); dsimp only [a, c] at this; omega
        rcases bgrw_bridge_mem_and_dist hbc hu with ⟨_, hd⟩ | ⟨_, hd⟩
        · omega
        · exact (bgrw_not_dist_peak hab hbc hac hu ⟨by omega, hd⟩).elim
  have hleft : ∀ k : ℕ, ∀ _ : k ≤ i.1,
      s.distNat u (v ⟨i.1 - k, by omega⟩) = s.distNat u (v i) + k := by
    intro k; induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro hk; rcases k with _ | _ | k'
      · simp
      · have hadj : s.adjNat (v ⟨i.1 - 1, by omega⟩) (v i) := by
          convert hv.adj ⟨i.1 - 1, by omega⟩ using 2 <;>
            apply Fin.ext <;> simp only [Fin.val_castSucc, Fin.val_succ]; omega
        have hle := hmin ⟨i.1 - 1, by omega⟩ (Finset.mem_univ _)
        rcases bgrw_bridge_mem_and_dist hadj hu with ⟨_, hd⟩ | ⟨_, hd⟩ <;> omega
      · let a : Fin (ℓ + 1) := ⟨i.1 - k', by omega⟩
        let b : Fin (ℓ + 1) := ⟨i.1 - (k' + 1), by omega⟩
        let c : Fin (ℓ + 1) := ⟨i.1 - (k' + 1 + 1), by omega⟩
        have ih0 : s.distNat u (v a) = s.distNat u (v i) + k' := ih k' (by omega) (by omega)
        have ih1 : s.distNat u (v b) = s.distNat u (v i) + (k' + 1) :=
          ih (k' + 1) (by omega) (by omega)
        have hc : (⟨i.1 - (k' + 1 + 1), _⟩ : Fin (ℓ + 1)) = c := rfl
        rw [hc]
        have hab : s.adjNat (v b) (v a) := by
          convert hv.adj ⟨i.1 - (k' + 1), by omega⟩ using 2 <;>
            apply Fin.ext <;> simp only [Fin.val_castSucc, Fin.val_succ, a, b]; omega
        have hbc : s.adjNat (v c) (v b) := by
          convert hv.adj ⟨i.1 - (k' + 2), by omega⟩ using 2 <;>
            apply Fin.ext <;> simp only [Fin.val_castSucc, Fin.val_succ, b, c]; omega
        have hac : v a ≠ v c := fun heq ↦ by
          have := congrArg Fin.val (hv.inj heq); dsimp only [a, c] at this; omega
        rcases bgrw_bridge_mem_and_dist hbc hu with ⟨_, hd⟩ | ⟨_, hd⟩
        · exact (bgrw_not_dist_peak (s.adjNat_symm hab) (s.adjNat_symm hbc) hac hu
            ⟨by omega, hd⟩).elim
        · omega
  refine ⟨i, fun j ↦ ?_⟩
  rcases le_total i.1 j.1 with hij | hji
  · have hr := hright (j.1 - i.1) (by omega)
    have hj_eq : (⟨i.1 + (j.1 - i.1), by omega⟩ : Fin (ℓ + 1)) = j := Fin.ext (by simp; omega)
    rw [hj_eq] at hr; rw [hr]; omega
  · have hl := hleft (i.1 - j.1) (by omega)
    have hj_eq : (⟨i.1 - (i.1 - j.1), by omega⟩ : Fin (ℓ + 1)) = j := Fin.ext (by simp; omega)
    rw [hj_eq] at hl; rw [hl]; omega

private lemma proj_unique {ℓ : ℕ} {d : Fin (ℓ + 1) → ℕ} {i₁ i₂ : Fin (ℓ + 1)}
    (h₁ : ∀ j : Fin (ℓ + 1), d j = d i₁ + max (i₁.1 - j.1) (j.1 - i₁.1))
    (h₂ : ∀ j : Fin (ℓ + 1), d j = d i₂ + max (i₂.1 - j.1) (j.1 - i₂.1)) : i₁ = i₂ := by
  have e1 := h₁ i₂; have e2 := h₂ i₁; exact Fin.ext (by omega)

/-- Nearest-point tree projection `π_𝒫(u) : Fin (ℓ + 1)` onto an induced path `v`. -/
noncomputable def pathProj {ℓ : ℕ} (s : BGRWState) (v : Fin (ℓ + 1) → ℕ) (u : ℕ) : Fin (ℓ + 1) :=
  @dite _ (∃ i : Fin (ℓ + 1), ∀ j : Fin (ℓ + 1),
      s.distNat u (v j) = s.distNat u (v i) + max (i.1 - j.1) (j.1 - i.1))
    (Classical.dec _) (fun h ↦ Classical.choose h) (fun _ ↦ 0)

theorem distNat_eq_add_pathProj {ℓ : ℕ} {s : BGRWState} {v : Fin (ℓ + 1) → ℕ}
    (hv : IsTreePath s v) {u : ℕ} (hu : u ∈ s.verts) (j : Fin (ℓ + 1)) :
    s.distNat u (v j) = s.distNat u (v (pathProj s v u)) +
      max ((pathProj s v u).1 - j.1) (j.1 - (pathProj s v u).1) := by
  have hex := exists_proj_of_isTreePath hv hu
  rw [show pathProj s v u = Classical.choose hex by simp [pathProj, hex]]
  exact Classical.choose_spec hex j

theorem pathProj_eq_iff {ℓ : ℕ} {s : BGRWState} {v : Fin (ℓ + 1) → ℕ}
    (hv : IsTreePath s v) {u : ℕ} (hu : u ∈ s.verts) {i : Fin (ℓ + 1)} :
    pathProj s v u = i ↔
      ∀ j : Fin (ℓ + 1), s.distNat u (v j) = s.distNat u (v i) + max (i.1 - j.1) (j.1 - i.1) :=
  ⟨fun h j ↦ h ▸ distNat_eq_add_pathProj hv hu j,
   fun hi ↦ proj_unique (distNat_eq_add_pathProj hv hu) hi⟩

@[simp] theorem pathProj_apply_path {ℓ : ℕ} {s : BGRWState} {v : Fin (ℓ + 1) → ℕ}
    (hv : IsTreePath s v) (i : Fin (ℓ + 1)) : pathProj s v (v i) = i := by
  have h0 := distNat_eq_add_pathProj hv (hv.mem i) i
  rw [s.distNat_self] at h0; exact Fin.ext (by omega)

theorem IsTreePath.distNat_eq {ℓ : ℕ} {s : BGRWState} {v : Fin (ℓ + 1) → ℕ}
    (hv : IsTreePath s v) (i j : Fin (ℓ + 1)) :
    s.distNat (v i) (v j) = max (i.1 - j.1) (j.1 - i.1) := by
  have h := distNat_eq_add_pathProj hv (hv.mem i) j
  rwa [pathProj_apply_path hv i, s.distNat_self, zero_add] at h

theorem IsTreePath.adjNat_iff_mem_pathNeighbors {ℓ : ℕ} {s : BGRWState} {v : Fin (ℓ + 1) → ℕ}
    (hv : IsTreePath s v) (i j : Fin (ℓ + 1)) :
    s.adjNat (v i) (v j) ↔ j ∈ pathNeighbors ℓ i := by
  rw [← s.distNat_eq_one_iff_adjNat, hv.distNat_eq, mem_pathNeighbors_iff]; omega

@[simp] theorem pathProj_jumpTo {ℓ : ℕ} (s : BGRWState) (v : Fin (ℓ + 1) → ℕ) (z u : ℕ) :
    pathProj (s.jumpTo z) v u = pathProj s v u := by
  have heq : (s.jumpTo z).distNat = s.distNat :=
    funext fun a ↦ funext fun b ↦ s.distNat_jumpTo z a b
  dsimp only [pathProj]; rw [heq]

theorem pathProj_addLeafAtPos_of_mem {ℓ : ℕ} {s : BGRWState} {v : Fin (ℓ + 1) → ℕ}
    (hv : IsTreePath s v) {u : ℕ} (hu : u ∈ s.verts) :
    pathProj s.addLeafAtPos v u = pathProj s v u := by
  rw [pathProj_eq_iff hv.addLeafAtPos (s.verts_addLeafAtPos ▸ mem_insert_of_mem _ hu)]
  intro j
  rw [s.distNat_addLeafAtPos_of_mem hu (hv.mem j), s.distNat_addLeafAtPos_of_mem hu (hv.mem _)]
  exact distNat_eq_add_pathProj hv hu j

theorem pathProj_addLeafAtPos_freshVertex {ℓ : ℕ} {s : BGRWState} {v : Fin (ℓ + 1) → ℕ}
    (hv : IsTreePath s v) :
    pathProj s.addLeafAtPos v s.freshVertex = pathProj s v s.posNat := by
  rw [pathProj_eq_iff hv.addLeafAtPos (s.verts_addLeafAtPos ▸ mem_insert _ _)]
  intro j
  rw [s.distNat_addLeafAtPos_freshVertex_left (hv.mem j),
    s.distNat_addLeafAtPos_freshVertex_left (hv.mem _),
    distNat_eq_add_pathProj hv s.posNat_mem_verts j]; omega

theorem pathProj_eq_of_adjNat_not_mem_range {ℓ : ℕ} {s : BGRWState} {v : Fin (ℓ + 1) → ℕ}
    (hv : IsTreePath s v) {u w : ℕ} (hu_not : u ∉ Set.range v) (hadj : s.adjNat u w) :
    pathProj s v w = pathProj s v u := by
  have hu : u ∈ s.verts := s.adjNat_mem_left hadj
  have hw : w ∈ s.verts := s.adjNat_mem_right hadj
  let iu := pathProj s v u
  let iw := pathProj s v w
  by_contra hne
  have hdu_pos : 1 ≤ s.distNat u (v iu) := by
    by_contra! h0
    exact hu_not ⟨iu, ((s.distNat_eq_zero_iff hu (hv.mem iu)).mp (by omega)).symm⟩
  have h1 := distNat_eq_add_pathProj hv hu iw
  change s.distNat u (v iw) = s.distNat u (v iu) + max (iu.1 - iw.1) (iw.1 - iu.1) at h1
  have h2 := distNat_eq_add_pathProj hv hw iu
  change s.distNat w (v iu) = s.distNat w (v iw) + max (iw.1 - iu.1) (iu.1 - iw.1) at h2
  have ht1 : s.distNat u (v iw) ≤ 1 + s.distNat w (v iw) := by
    have ht := s.distNat_triangle hu hw (hv.mem iw)
    rwa [s.distNat_eq_one_iff_adjNat.mpr hadj] at ht
  have ht2 : s.distNat w (v iu) ≤ 1 + s.distNat u (v iu) := by
    have ht := s.distNat_triangle hw hu (hv.mem iu)
    rwa [s.distNat_eq_one_iff_adjNat.mpr (s.adjNat_symm hadj)] at ht
  have hne_val : iu.1 ≠ iw.1 := fun h ↦ hne (Fin.ext h).symm
  have hdiff1 : max (iu.1 - iw.1) (iw.1 - iu.1) = 1 := by omega
  have hadj_vw : s.adjNat (v iu) (v iw) :=
    (hv.adjNat_iff_mem_pathNeighbors iu iw).mpr (by rw [mem_pathNeighbors_iff]; omega)
  let vi_u : s.verts := ⟨v iu, hv.mem iu⟩
  let vi_w : s.verts := ⟨v iw, hv.mem iw⟩
  let vu : s.verts := ⟨u, hu⟩
  let vw : s.verts := ⟨w, hw⟩
  have hbr := s.isTree.isBridge_of_adj ((s.adjNat_coe vi_u vi_w).mp hadj_vw)
  have hvu_mem : vu ∈ s.graph.bridgeReachSet vi_u vi_w :=
    (bgrw_bridge_mem_and_dist hadj_vw hu).elim And.left (fun ⟨_, hd⟩ ↦ by omega)
  have hvw_mem : vw ∈ s.graph.bridgeReachSet vi_w vi_u :=
    (bgrw_bridge_mem_and_dist hadj_vw hw).elim (fun ⟨_, hd⟩ ↦ by omega) And.left
  have heq := hbr.eq_of_mem_bridgeReachSet_of_adj_or_eq hvu_mem hvw_mem
    (Or.inl ((s.adjNat_coe vu vw).mp hadj))
  exact hu_not ⟨iu, (congrArg Subtype.val heq.1).symm⟩

/-- Off-path degree configuration `B_𝒫(s) : PreBackbone ℓ` counting off-path neighbors of `v_i`. -/
noncomputable def pathBackbone {ℓ : ℕ} (s : BGRWState) (v : Fin (ℓ + 1) → ℕ) : PreBackbone ℓ where
  loops i := (s.neighborFinsetNat (v i) \ Finset.univ.image v).card

theorem pathBackbone_loops {ℓ : ℕ} (s : BGRWState) (v : Fin (ℓ + 1) → ℕ) (i : Fin (ℓ + 1)) :
    (pathBackbone s v).loops i = (s.neighborFinsetNat (v i) \ Finset.univ.image v).card := by rfl

@[simp] theorem pathBackbone_jumpTo {ℓ : ℕ} (s : BGRWState) (v : Fin (ℓ + 1) → ℕ) (z : ℕ) :
    pathBackbone (s.jumpTo z) v = pathBackbone s v := by
  ext i
  have hnb : (s.jumpTo z).neighborFinsetNat (v i) = s.neighborFinsetNat (v i) := by
    ext w; simp
  simp [pathBackbone, hnb]

theorem pathBackbone_addLeafAtPos_of_not_mem_range {ℓ : ℕ} {s : BGRWState}
    {v : Fin (ℓ + 1) → ℕ} (hv : IsTreePath s v) (hpos : s.posNat ∉ Set.range v) :
    pathBackbone s.addLeafAtPos v = pathBackbone s v := by
  ext i
  have hvm : v i ≠ s.freshVertex := fun h ↦ s.freshVertex_not_mem_verts (h ▸ hv.mem i)
  have hvp : v i ≠ s.posNat := fun h ↦ hpos ⟨i, h⟩
  simp [pathBackbone, s.neighborFinsetNat_addLeafAtPos_of_ne hvm hvp]

theorem pathBackbone_addLeafAtPos_of_posNat_eq {ℓ : ℕ} {s : BGRWState} {v : Fin (ℓ + 1) → ℕ}
    (hv : IsTreePath s v) {i : Fin (ℓ + 1)} (hpos : s.posNat = v i) :
    pathBackbone s.addLeafAtPos v = (pathBackbone s v).addLoop i := by
  ext j
  have hjm : v j ≠ s.freshVertex := fun h ↦ s.freshVertex_not_mem_verts (h ▸ hv.mem j)
  by_cases hji : j = i
  · subst hji
    rw [PreBackbone.loops_addLoop_self, pathBackbone_loops, pathBackbone_loops, ← hpos,
      s.neighborFinsetNat_addLeafAtPos_posNat]
    have hm_not_im : s.freshVertex ∉ Finset.univ.image v := by
      simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
      exact fun k hk ↦ s.freshVertex_not_mem_verts (hk ▸ hv.mem k)
    have hm_not_nb : s.freshVertex ∉ s.neighborFinsetNat s.posNat := fun h ↦
      s.freshVertex_not_mem_verts (s.mem_of_mem_neighborFinsetNat h)
    have hins : insert s.freshVertex (s.neighborFinsetNat s.posNat) \ Finset.univ.image v =
        insert s.freshVertex (s.neighborFinsetNat s.posNat \ Finset.univ.image v) := by
      ext w; simp only [Finset.mem_sdiff, Finset.mem_insert]
      exact ⟨fun ⟨hw1, hw2⟩ ↦ hw1.elim Or.inl fun h ↦ Or.inr ⟨h, hw2⟩,
        fun h ↦ h.elim (fun hw ↦ ⟨Or.inl hw, hw ▸ hm_not_im⟩) fun ⟨h1, h2⟩ ↦ ⟨Or.inr h1, h2⟩⟩
    rw [hins, Finset.card_insert_of_notMem (by simp [hm_not_nb])]
  · rw [PreBackbone.loops_addLoop_of_ne _ hji, pathBackbone_loops, pathBackbone_loops,
      s.neighborFinsetNat_addLeafAtPos_of_ne hjm (fun h ↦ hji (hv.inj (h.trans hpos)))]

theorem IsTreePath.neighborFinsetNat_inter_image {ℓ : ℕ} {s : BGRWState} {v : Fin (ℓ + 1) → ℕ}
    (hv : IsTreePath s v) (i : Fin (ℓ + 1)) :
    s.neighborFinsetNat (v i) ∩ Finset.univ.image v = (pathNeighbors ℓ i).image v := by
  ext z; simp only [Finset.mem_inter, BGRWState.mem_neighborFinsetNat, Finset.mem_image,
    Finset.mem_univ, true_and]
  constructor
  · rintro ⟨hadj, j, rfl⟩
    exact ⟨j, (hv.adjNat_iff_mem_pathNeighbors i j).mp hadj, rfl⟩
  · rintro ⟨j, hj, rfl⟩
    exact ⟨(hv.adjNat_iff_mem_pathNeighbors i j).mpr hj, j, rfl⟩

theorem IsTreePath.degNat_eq_edgeDeg {ℓ : ℕ} {s : BGRWState} {v : Fin (ℓ + 1) → ℕ}
    (hv : IsTreePath s v) (i : Fin (ℓ + 1)) :
    s.degNat (v i) = (pathBackbone s v).edgeDeg i := by
  rw [BGRWState.degNat_def, PreBackbone.edgeDeg_def, pathBackbone_loops,
    ← Finset.card_inter_add_card_sdiff (s.neighborFinsetNat (v i)) (Finset.univ.image v),
    hv.neighborFinsetNat_inter_image i, Finset.card_image_of_injective _ hv.inj]

/-- Canonical geodesic path `(v_0 = y, ..., v_ℓ = s.posNat)` from `y ∈ s.verts` to `s.posNat`. -/
noncomputable def geodesicPath (s : BGRWState) {y : ℕ} (hy : y ∈ s.verts)
    (i : Fin (s.distNat y s.posNat + 1)) : ℕ :=
  ((Classical.choose (s.isTree.connected.exists_path_of_dist ⟨y, hy⟩ s.pos)).getVert i.1).1

@[simp] theorem geodesicPath_zero (s : BGRWState) {y : ℕ} (hy : y ∈ s.verts) :
    geodesicPath s hy 0 = y := by
  simp [geodesicPath]

@[simp] theorem geodesicPath_last (s : BGRWState) {y : ℕ} (hy : y ∈ s.verts) :
    geodesicPath s hy (Fin.last (s.distNat y s.posNat)) = s.posNat := by
  let p := Classical.choose (s.isTree.connected.exists_path_of_dist ⟨y, hy⟩ s.pos)
  have hp := Classical.choose_spec (s.isTree.connected.exists_path_of_dist ⟨y, hy⟩ s.pos)
  have hl : s.distNat y s.posNat = p.length := by
    rw [s.distNat_of_mem hy s.posNat_mem_verts]; exact hp.2.symm
  change (p.getVert (s.distNat y s.posNat)).1 = s.posNat
  rw [hl, Walk.getVert_length]; rfl

theorem isTreePath_geodesicPath (s : BGRWState) {y : ℕ} (hy : y ∈ s.verts) :
    IsTreePath s (geodesicPath s hy) := by
  let p := Classical.choose (s.isTree.connected.exists_path_of_dist ⟨y, hy⟩ s.pos)
  have hp := Classical.choose_spec (s.isTree.connected.exists_path_of_dist ⟨y, hy⟩ s.pos)
  have hl : p.length = s.distNat y s.posNat := by
    rw [s.distNat_of_mem hy s.posNat_mem_verts]; exact hp.2
  refine ⟨fun j ↦ (p.getVert j.1).2, fun i j hij ↦ ?_, fun j ↦ ?_⟩
  · have hsub : p.getVert i.1 = p.getVert j.1 := Subtype.ext hij
    rw [p.getVert_eq_support_getElem (by omega), p.getVert_eq_support_getElem (by omega),
      hp.1.support_nodup.getElem_inj_iff] at hsub
    exact Fin.ext hsub
  · exact (s.adjNat_coe (p.getVert j.1) (p.getVert (j.1 + 1))).mpr (p.adj_getVert_succ (by omega))

/-- Backbone graph transformation `ℬ(T, y, x)` (`loopprocess.tex:123-130`,
`\label{fig:backbonetransform}`) sending `(s, y)` to a loop configuration of length
`s.distNat y s.posNat`. -/
noncomputable def backboneTransform (s : BGRWState) {y : ℕ} (hy : y ∈ s.verts) :
    PreBackbone (s.distNat y s.posNat) :=
  pathBackbone s (geodesicPath s hy)

theorem backboneTransform_def (s : BGRWState) {y : ℕ} (hy : y ∈ s.verts) :
    backboneTransform s hy = pathBackbone s (geodesicPath s hy) := by rfl

theorem loops_backboneTransform (s : BGRWState) {y : ℕ} (hy : y ∈ s.verts)
    (i : Fin (s.distNat y s.posNat + 1)) :
    (backboneTransform s hy).loops i =
      (s.neighborFinsetNat (geodesicPath s hy i) \
        Finset.univ.image (geodesicPath s hy)).card := by rfl

/-- When `1 ≤ s.distNat y s.posNat` and `2 ≤ s.degAtPos`, `backboneTransform s hy` is a valid
backbone (`1 ≤ loops (Fin.last ℓ)`). -/
theorem isBackbone_backboneTransform {s : BGRWState} {y : ℕ} (hy : y ∈ s.verts)
    (hℓ : 1 ≤ s.distNat y s.posNat) (hdeg : 2 ≤ s.degAtPos) :
    (backboneTransform s hy).IsBackbone := by
  have heq := (isTreePath_geodesicPath s hy).degNat_eq_edgeDeg (Fin.last (s.distNat y s.posNat))
  rw [geodesicPath_last, ← BGRWState.degAtPos_def, ← backboneTransform_def,
    PreBackbone.edgeDeg_last hℓ] at heq
  rw [PreBackbone.isBackbone_iff]; omega

/-- Vertex `y` is an ancestor of `x` with respect to `root` in the tree `s` iff `y` lies on the
geodesic between `root` and `x`. -/
@[expose] def BGRWState.IsAncestor (s : BGRWState) (root y x : ℕ) : Prop :=
  root ∈ s.verts ∧ y ∈ s.verts ∧ x ∈ s.verts ∧
    s.distNat root x = s.distNat root y + s.distNat y x

theorem BGRWState.isAncestor_def (s : BGRWState) (root y x : ℕ) :
    s.IsAncestor root y x = (root ∈ s.verts ∧ y ∈ s.verts ∧ x ∈ s.verts ∧
      s.distNat root x = s.distNat root y + s.distNat y x) := by rfl

@[simp, grind =] theorem BGRWState.isAncestor_iff {s : BGRWState} {root y x : ℕ} :
    s.IsAncestor root y x ↔ root ∈ s.verts ∧ y ∈ s.verts ∧ x ∈ s.verts ∧
      s.distNat root x = s.distNat root y + s.distNat y x := by rfl

/-- For any `root ∈ s.verts` and `ℓ ≤ s.distNat root s.posNat`, there is a unique ancestor `y` of
`s.posNat` with respect to `root` at distance `ℓ` from `s.posNat`. -/
theorem existsUnique_ancestor_of_le_distNat (s : BGRWState) {root : ℕ} (hroot : root ∈ s.verts)
    {ℓ : ℕ} (hℓ : ℓ ≤ s.distNat root s.posNat) :
    ∃! y : ℕ, s.IsAncestor root y s.posNat ∧ s.distNat y s.posNat = ℓ := by
  let D := s.distNat root s.posNat
  let v := geodesicPath s hroot
  have hv := isTreePath_geodesicPath s hroot
  let idx : Fin (D + 1) := ⟨D - ℓ, by omega⟩
  have h2 : s.distNat (v idx) s.posNat = ℓ := by
    have hd := hv.distNat_eq idx (Fin.last D)
    rw [geodesicPath_last s hroot] at hd; rw [hd]; simp [idx]; omega
  refine ⟨v idx, ⟨⟨hroot, hv.mem idx, s.posNat_mem_verts, ?_⟩, h2⟩, fun z ⟨hz_anc, hz_dist⟩ ↦ ?_⟩
  · have hd := hv.distNat_eq 0 idx
    rw [geodesicPath_zero s hroot] at hd
    have h1 : s.distNat root (v idx) = D - ℓ := by rw [hd]; simp [idx]
    change D = _ + _; rw [h1, h2]; omega
  · obtain ⟨_, hz_mem, _, hz_sum⟩ := hz_anc
    let iz := pathProj s v z
    have hv0 : v 0 = root := geodesicPath_zero s hroot
    have hvD : v (Fin.last D) = s.posNat := geodesicPath_last s hroot
    have hd0 := distNat_eq_add_pathProj hv hz_mem 0
    change s.distNat z (v 0) = s.distNat z (v iz) + max (iz.1 - 0) (0 - iz.1) at hd0
    have hdD := distNat_eq_add_pathProj hv hz_mem (Fin.last D)
    change s.distNat z (v (Fin.last D)) = s.distNat z (v iz) + max (iz.1 - D) (D - iz.1) at hdD
    rw [hv0, s.distNat_comm z root, show max (iz.1 - 0) (0 - iz.1) = iz.1 by omega] at hd0
    rw [hvD, show max (iz.1 - D) (D - iz.1) = D - iz.1 by have := iz.2; omega] at hdD
    have hdist0 : s.distNat z (v iz) = 0 := by change D = _ at hz_sum; omega
    have hiz_eq : iz = idx := Fin.ext (by simp only [idx]; omega)
    exact ((s.distNat_eq_zero_iff hz_mem (hv.mem iz)).mp hdist0).trans (congrArg v hiz_eq)

end BackboneTransform

/-! ### 3. Step-by-step hitting-time domination and quantile coupling (Proposition 4.14) -/

section Coupling

/-- Exact `T`-step hitting-time domination: along any induced tree path `v : Fin (ℓ + 1) → ℕ`
(`1 ≤ ℓ`), if `pathProj s v s.posNat = i` with `0 < i.1` and `0 ≤ p ≤ 1`, then
`ℙ_{s, p}(η_{v 0} ≤ T) ≤ ℙ^loop_{(B_𝒫(s), i), p}(η^loop_0 ≤ T)`. -/
theorem bgrwStateLaw_etaHit_le_loopLaw_etaLoopZero {ℓ : ℕ} (hℓ : 1 ≤ ℓ) {p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ∀ (T : ℕ) (s : BGRWState) (v : Fin (ℓ + 1) → ℕ), IsTreePath s v →
      ∀ (i : Fin (ℓ + 1)), 0 < i.1 → pathProj s v s.posNat = i →
        bgrwStateLaw s p {ω | etaHit (v 0) ω ≤ (T : ℕ∞)} ≤
          loopLaw ℓ p (pathBackbone s v) i {ξ | etaLoopZero ξ ≤ (T : ℕ∞)}
  | 0, s, v, _, _, _, _ => by
    have heq : {ω : ℕ → BGRWState | etaHit (v 0) ω ≤ ((0 : ℕ) : ℕ∞)} = ∅ := by
      ext ω; simp only [mem_ofPred_eq, Nat.cast_zero, mem_empty_iff_false, iff_false]
      exact not_etaHit_le_zero (v 0) ω
    rw [heq, measure_empty]; exact zero_le
  | T + 1, s, v, hv, i, hi, hproj => by
    let g_bgrw (s' : BGRWState) : ℝ≥0∞ :=
      if s'.posNat = v 0 then 1 else bgrwStateLaw s' p {ω | etaHit (v 0) ω ≤ (T : ℕ∞)}
    let g_loop (q : LoopState ℓ) : ℝ≥0∞ :=
      if q.2.1 = 0 then 1 else loopLaw ℓ p q.1 q.2 {ξ | etaLoopZero ξ ≤ (T : ℕ∞)}
    rw [bgrwStateLaw_etaHit_le_succ, loopLaw_etaLoopZero_le_succ]
    change ∫⁻ s', g_bgrw s' ∂bgrwKernel p s ≤
      ∫⁻ q, g_loop q ∂loopKernel ℓ p (pathBackbone s v, i)
    by_cases hmem : s.posNat ∈ Set.range v
    · obtain ⟨i₀, hi₀⟩ := hmem
      have hi₀_eq : i₀ = i := by rw [← hproj, ← hi₀, pathProj_apply_path hv]
      subst i₀
      have hpos : s.posNat = v i := hi₀.symm
      have hstep_walk : ∀ (t : BGRWState), IsTreePath t v → t.posNat = v i →
          (∑ z ∈ t.neighborFinsetNat t.posNat,
            ENNReal.ofReal (1 / (t.degAtPos : ℝ)) * g_bgrw (t.jumpTo z)) ≤
            ∫⁻ q, g_loop q ∂loopWalkStep (pathBackbone t v) i := by
        intro t ht ht_pos
        have hdeg_eq : t.degAtPos = (pathBackbone t v).edgeDeg i := by
          rw [BGRWState.degAtPos_def, ht_pos, ht.degNat_eq_edgeDeg i]
        have hd0 : (pathBackbone t v).edgeDeg i ≠ 0 :=
          Nat.pos_iff_ne_zero.mp ((pathBackbone t v).one_le_edgeDeg hℓ i)
        rw [hdeg_eq, ht_pos, lintegral_loopWalkStep, ite_eq_right hd0]
        let B' := pathBackbone t v
        let w := ENNReal.ofReal (1 / (B'.edgeDeg i : ℝ))
        have hpart : (∑ z ∈ t.neighborFinsetNat (v i), w * g_bgrw (t.jumpTo z)) =
            (∑ z ∈ t.neighborFinsetNat (v i) ∩ Finset.univ.image v, w * g_bgrw (t.jumpTo z)) +
            (∑ z ∈ t.neighborFinsetNat (v i) \ Finset.univ.image v,
              w * g_bgrw (t.jumpTo z)) := by
          rw [← Finset.sum_sdiff (f := fun z ↦ w * g_bgrw (t.jumpTo z))
            (Finset.inter_subset_left (s₁ := t.neighborFinsetNat (v i))
              (s₂ := Finset.univ.image v)), add_comm]
          congr 1; refine Finset.sum_congr ?_ fun _ _ ↦ rfl
          ext z; simp only [Finset.mem_sdiff, Finset.mem_inter]; tauto
        rw [hpart]; refine add_le_add ?_ ?_
        · rw [ht.neighborFinsetNat_inter_image i, Finset.sum_image (fun a _ b _ hab ↦ ht.inj hab)]
          refine Finset.sum_le_sum fun j _ ↦ mul_le_mul_right ?_ w
          have hpj : (t.jumpTo (v j)).posNat = v j := t.posNat_jumpTo_of_mem (ht.mem j)
          by_cases hj0 : j.1 = 0
          · have hjeq : j = 0 := Fin.ext hj0
            dsimp only [g_bgrw, g_loop]; rw [hpj, hjeq, ite_eq_left rfl]; simp
          · have hvj0 : v j ≠ v 0 := fun h ↦ hj0 (congrArg Fin.val (ht.inj h))
            dsimp only [g_bgrw, g_loop]; rw [hpj, ite_eq_right hvj0, ite_eq_right hj0]
            have hih := bgrwStateLaw_etaHit_le_loopLaw_etaLoopZero hℓ hp0 hp1 T (t.jumpTo (v j)) v
              (ht.jumpTo (v j)) j (Nat.pos_of_ne_zero hj0)
              (by rw [hpj, pathProj_jumpTo, pathProj_apply_path ht])
            rwa [pathBackbone_jumpTo] at hih
        · let O := t.neighborFinsetNat (v i) \ Finset.univ.image v
          have hO_card : O.card = B'.loops i := rfl
          have hbound_O : ∀ z ∈ O, g_bgrw (t.jumpTo z) ≤ g_loop (B', i) := fun z hz ↦ by
            rcases Finset.mem_sdiff.mp hz with ⟨hz_nb, hz_nim⟩
            have hz_nrange : z ∉ Set.range v := fun ⟨k, hk⟩ ↦
              hz_nim (Finset.mem_image.mpr ⟨k, Finset.mem_univ k, hk⟩)
            have hadj_z : t.adjNat z (v i) := t.adjNat_symm (t.mem_neighborFinsetNat.mp hz_nb)
            have hproj_z : pathProj t v z = i := by
              rw [← pathProj_eq_of_adjNat_not_mem_range ht hz_nrange hadj_z, pathProj_apply_path ht]
            have hpz : (t.jumpTo z).posNat = z :=
              t.posNat_jumpTo_of_mem (t.mem_of_mem_neighborFinsetNat hz_nb)
            dsimp only [g_bgrw, g_loop]
            rw [hpz, ite_eq_right (fun h ↦ hz_nrange ⟨0, h.symm⟩), ite_eq_right hi.ne']
            have hih := bgrwStateLaw_etaHit_le_loopLaw_etaLoopZero hℓ hp0 hp1 T (t.jumpTo z) v
              (ht.jumpTo z) i hi (by rw [hpz, pathProj_jumpTo, hproj_z])
            rwa [pathBackbone_jumpTo] at hih
          calc ∑ z ∈ O, w * g_bgrw (t.jumpTo z)
            _ ≤ ∑ _z ∈ O, w * g_loop (B', i) :=
                Finset.sum_le_sum fun z hz ↦ mul_le_mul_right (hbound_O z hz) w
            _ = ENNReal.ofReal ((B'.loops i : ℝ) / (B'.edgeDeg i : ℝ)) * g_loop (B', i) := by
                rw [Finset.sum_const, hO_card, nsmul_eq_mul, ← mul_assoc]; congr 1
                rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
                  mul_one_div]
      have hd_s : s.degAtPos = (pathBackbone s v).edgeDeg i := by
        rw [BGRWState.degAtPos_def, hpos, hv.degNat_eq_edgeDeg i]
      have hd_pos : 1 ≤ s.degAtPos := hd_s ▸ (pathBackbone s v).one_le_edgeDeg hℓ i
      rw [lintegral_bgrwKernel, clampProb_eq_self hp0 hp1, ite_eq_right (by omega),
        lintegral_loopKernel_of_mem_Icc hp0 hp1]
      have hgrow_deg : (s.addLeafAtPos.degAtPos : ℝ) = (s.degAtPos : ℝ) + 1 := by
        rw [BGRWState.degAtPos_def, s.posNat_addLeafAtPos, s.degNat_addLeafAtPos_posNat,
          Nat.cast_add, Nat.cast_one]
      have h1 : (∑ y ∈ s.addLeafAtPos.neighborFinsetNat s.posNat,
            ENNReal.ofReal (p / (s.degAtPos + 1 : ℝ)) * g_bgrw (s.addLeafAtPos.jumpTo y)) ≤
          ENNReal.ofReal p *
            ∫⁻ q, g_loop q ∂loopWalkStep ((pathBackbone s v).addLoop i) i := by
        have hrew : (∑ y ∈ s.addLeafAtPos.neighborFinsetNat s.posNat,
              ENNReal.ofReal (p / (s.degAtPos + 1 : ℝ)) * g_bgrw (s.addLeafAtPos.jumpTo y)) =
            ENNReal.ofReal p * ∑ y ∈ s.addLeafAtPos.neighborFinsetNat s.addLeafAtPos.posNat,
              ENNReal.ofReal (1 / (s.addLeafAtPos.degAtPos : ℝ)) *
                g_bgrw (s.addLeafAtPos.jumpTo y) := by
          rw [Finset.mul_sum, s.posNat_addLeafAtPos, hgrow_deg]
          exact Finset.sum_congr rfl fun _ _ ↦ by
            rw [← mul_assoc, ← ENNReal.ofReal_mul hp0, mul_one_div]
        rw [hrew, ← pathBackbone_addLeafAtPos_of_posNat_eq hv hpos]
        exact mul_le_mul_right
          (hstep_walk s.addLeafAtPos hv.addLeafAtPos (s.posNat_addLeafAtPos.trans hpos)) _
      have h2 : (∑ y ∈ s.neighborFinsetNat s.posNat,
            ENNReal.ofReal ((1 - p) / (s.degAtPos : ℝ)) * g_bgrw (s.jumpTo y)) ≤
          ENNReal.ofReal (1 - p) * ∫⁻ q, g_loop q ∂loopWalkStep (pathBackbone s v) i := by
        have hrew : (∑ y ∈ s.neighborFinsetNat s.posNat,
              ENNReal.ofReal ((1 - p) / (s.degAtPos : ℝ)) * g_bgrw (s.jumpTo y)) =
            ENNReal.ofReal (1 - p) * ∑ y ∈ s.neighborFinsetNat s.posNat,
              ENNReal.ofReal (1 / (s.degAtPos : ℝ)) * g_bgrw (s.jumpTo y) := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ ↦ by
            rw [← mul_assoc, ← ENNReal.ofReal_mul (sub_nonneg.mpr hp1), mul_one_div]
        rw [hrew]; exact mul_le_mul_right (hstep_walk s hv hpos) _
      exact add_le_add h1 h2
    · let c := loopLaw ℓ p (pathBackbone s v) i {ξ | etaLoopZero ξ ≤ (T : ℕ∞)}
      have hc_le : ∀ (t : BGRWState), IsTreePath t v → pathBackbone t v = pathBackbone s v →
          pathProj t v t.posNat = i → g_bgrw t ≤ c := fun t ht hBt hpt ↦ by
        have ht0 : t.posNat ≠ v 0 := fun h0 ↦ by
          rw [h0, pathProj_apply_path ht] at hpt; exact hi.ne (congrArg Fin.val hpt)
        dsimp only [g_bgrw]; rw [ite_eq_right ht0]
        exact (bgrwStateLaw_etaHit_le_loopLaw_etaLoopZero hℓ hp0 hp1 T t v ht i hi hpt).trans_eq
          (by rw [hBt])
      have hgrow_item : ∀ z ∈ s.addLeafAtPos.neighborFinsetNat s.posNat,
          g_bgrw (s.addLeafAtPos.jumpTo z) ≤ c := fun z hz ↦ by
        have hadj : s.addLeafAtPos.adjNat s.addLeafAtPos.posNat z :=
          s.posNat_addLeafAtPos.symm ▸ s.addLeafAtPos.mem_neighborFinsetNat.mp hz
        have hpz : (s.addLeafAtPos.jumpTo z).posNat = z :=
          s.addLeafAtPos.posNat_jumpTo_of_mem (s.addLeafAtPos.mem_of_mem_neighborFinsetNat hz)
        refine hc_le _ (hv.addLeafAtPos.jumpTo z) ?_ ?_
        · rw [pathBackbone_jumpTo, pathBackbone_addLeafAtPos_of_not_mem_range hv hmem]
        · rw [hpz, pathProj_jumpTo,
            pathProj_eq_of_adjNat_not_mem_range hv.addLeafAtPos
              (s.posNat_addLeafAtPos.symm ▸ hmem) hadj,
            s.posNat_addLeafAtPos, pathProj_addLeafAtPos_of_mem hv s.posNat_mem_verts, hproj]
      have hstay_item : ∀ z ∈ s.neighborFinsetNat s.posNat, g_bgrw (s.jumpTo z) ≤ c := fun z hz ↦ by
        have hadj : s.adjNat s.posNat z := s.mem_neighborFinsetNat.mp hz
        have hpz : (s.jumpTo z).posNat = z :=
          s.posNat_jumpTo_of_mem (s.mem_of_mem_neighborFinsetNat hz)
        refine hc_le _ (hv.jumpTo z) (pathBackbone_jumpTo s v z) ?_
        rw [hpz, pathProj_jumpTo, pathProj_eq_of_adjNat_not_mem_range hv hmem hadj, hproj]
      have hlin_le : ∫⁻ s', g_bgrw s' ∂bgrwKernel p s ≤ ∫⁻ _, c ∂bgrwKernel p s := by
        rw [lintegral_bgrwKernel, lintegral_bgrwKernel]
        refine add_le_add (Finset.sum_le_sum fun z hz ↦ mul_le_mul_right (hgrow_item z hz) _) ?_
        split_ifs
        · exact mul_le_mul_right (hc_le s hv rfl hproj) _
        · exact Finset.sum_le_sum fun z hz ↦ mul_le_mul_right (hstay_item z hz) _
      rw [lintegral_const, measure_univ, mul_one] at hlin_le
      refine hlin_le.trans ?_
      dsimp only [g_loop]; rw [← loopLaw_etaLoopZero_le_succ]
      exact measure_mono fun ξ (hξ : etaLoopZero ξ ≤ (T : ℕ∞)) ↦
        hξ.trans (Nat.cast_le.mpr (Nat.le_succ T))

/-- Hitting-time CDF domination specialized to `backboneTransform s₀ hy` at `Fin.last ℓ`. -/
theorem bgrwStateLaw_etaHit_le_loopLaw_backboneTransform {s₀ : BGRWState} {y : ℕ}
    (hy : y ∈ s₀.verts) (hℓ : 1 ≤ s₀.distNat y s₀.posNat) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (T : ℕ) :
    bgrwStateLaw s₀ p {ω | etaHit y ω ≤ (T : ℕ∞)} ≤
      loopLaw (s₀.distNat y s₀.posNat) p (backboneTransform s₀ hy)
        (Fin.last (s₀.distNat y s₀.posNat)) {ξ | etaLoopZero ξ ≤ (T : ℕ∞)} := by
  have hv := isTreePath_geodesicPath s₀ hy
  have hproj : pathProj s₀ (geodesicPath s₀ hy) s₀.posNat =
      Fin.last (s₀.distNat y s₀.posNat) := by
    have hp := pathProj_apply_path hv (Fin.last (s₀.distNat y s₀.posNat))
    rwa [geodesicPath_last s₀ hy] at hp
  have hdom := bgrwStateLaw_etaHit_le_loopLaw_etaLoopZero hℓ hp0 hp1 T s₀ (geodesicPath s₀ hy) hv
    (Fin.last _) (by simp; omega) hproj
  rwa [geodesicPath_zero s₀ hy, ← backboneTransform_def] at hdom

/-- Generalized inverse (quantile map) `q_ν : ℝ → ℕ∞` of a probability measure `ν` on `ℕ∞`. -/
private noncomputable def enatQuantile (ν : Measure ℕ∞) (u : ℝ) : ℕ∞ :=
  ⨅ T ∈ {T : ℕ | ENNReal.ofReal u ≤ ν (Set.Iic (T : ℕ∞))}, (T : ℕ∞)

private lemma enatQuantile_le_coe_iff (ν : Measure ℕ∞) (u : ℝ) (T : ℕ) :
    enatQuantile ν u ≤ (T : ℕ∞) ↔ ENNReal.ofReal u ≤ ν (Set.Iic (T : ℕ∞)) := by
  refine ⟨fun h ↦ ?_, fun h ↦ iInf₂_le T h⟩
  by_contra! hlt
  have hgt : ((T + 1 : ℕ) : ℕ∞) ≤ enatQuantile ν u := le_iInf₂ fun k hk ↦ by
    have hnk : ¬k ≤ T := fun hkT ↦ not_le_of_gt hlt
      (hk.trans (measure_mono (Iic_subset_Iic.mpr (Nat.cast_le.mpr hkT))))
    exact_mod_cast (show T + 1 ≤ k by omega)
  exact Nat.not_succ_le_self T (by exact_mod_cast hgt.trans h)

private lemma enatQuantile_anti {ν₁ ν₂ : Measure ℕ∞}
    (hdom : ∀ T : ℕ, ν₁ (Set.Iic (T : ℕ∞)) ≤ ν₂ (Set.Iic (T : ℕ∞))) (u : ℝ) :
    enatQuantile ν₂ u ≤ enatQuantile ν₁ u :=
  biInf_mono fun T hT ↦ hT.trans (hdom T)

private lemma measurable_enatQuantile (ν : Measure ℕ∞) [IsProbabilityMeasure ν] :
    Measurable (enatQuantile ν) :=
  measurable_to_enat_of_le fun T ↦ by
    have heq : {u : ℝ | enatQuantile ν u ≤ (T : ℕ∞)} = Set.Iic (ν (Set.Iic (T : ℕ∞))).toReal := by
      ext u; simp only [mem_ofPred_eq, enatQuantile_le_coe_iff, mem_Iic]
      exact ENNReal.ofReal_le_iff_le_toReal (measure_ne_top ν _)
    rw [heq]; exact measurableSet_Iic

private lemma unitLebesgue_preimage_enatQuantile (ν : Measure ℕ∞) [IsProbabilityMeasure ν]
    (a : ℕ∞) :
    (volume.restrict (Ioc (0 : ℝ) 1)) (enatQuantile ν ⁻¹' {a}) = ν {a} := by
  let lam := volume.restrict (Ioc (0 : ℝ) 1)
  have hlam_univ : lam univ = 1 := by
    rw [Measure.restrict_apply_univ, Real.volume_Ioc]; norm_num
  have hcdf : ∀ T : ℕ, lam {u : ℝ | enatQuantile ν u ≤ (T : ℕ∞)} = ν (Set.Iic (T : ℕ∞)) := by
    intro T
    let c := (ν (Set.Iic (T : ℕ∞))).toReal
    have hc1 : c ≤ 1 := by
      simpa using ENNReal.toReal_mono ENNReal.one_ne_top (prob_le_one (μ := ν) (s := Iic (T : ℕ∞)))
    have heq : {u : ℝ | enatQuantile ν u ≤ (T : ℕ∞)} ∩ Ioc (0 : ℝ) 1 = Ioc (0 : ℝ) c := by
      ext u; simp only [mem_inter_iff, mem_ofPred_eq, enatQuantile_le_coe_iff,
        ENNReal.ofReal_le_iff_le_toReal (measure_ne_top ν _), mem_Ioc]
      exact ⟨fun ⟨huc, hu0, _⟩ ↦ ⟨hu0, huc⟩, fun ⟨hu0, huc⟩ ↦ ⟨huc, hu0, huc.trans hc1⟩⟩
    have hm : MeasurableSet {u : ℝ | enatQuantile ν u ≤ (T : ℕ∞)} :=
      (measurable_enatQuantile ν) (DiscreteMeasurableSpace.forall_measurableSet (Iic (T : ℕ∞)))
    rw [Measure.restrict_apply hm, heq, Real.volume_Ioc, sub_zero,
      ENNReal.ofReal_toReal (measure_ne_top ν _)]
  cases a with
  | top =>
    have hun_q : enatQuantile ν ⁻¹' ({⊤} : Set ℕ∞) =
        (⋃ T : ℕ, {u : ℝ | enatQuantile ν u ≤ (T : ℕ∞)})ᶜ := by
      ext u; simp only [mem_preimage, mem_singleton_iff, mem_compl_iff, mem_iUnion, mem_ofPred_eq,
        not_exists]
      cases h : enatQuantile ν u with
      | top => simp
      | coe T =>
        simp only [ENat.natCast_ne_top, false_iff, Classical.not_forall, not_not]; exact ⟨T, le_rfl⟩
    have hun_ν : ({⊤} : Set ℕ∞) = (⋃ T : ℕ, Set.Iic (T : ℕ∞))ᶜ := by
      ext z; cases z with
      | top => simp
      | coe T =>
        simp only [mem_singleton_iff, ENat.natCast_ne_top, mem_compl_iff, mem_iUnion, mem_Iic,
          false_iff, not_exists, not_le]; exact fun h ↦ lt_irrefl _ (h T)
    have hm_u : MeasurableSet (⋃ T : ℕ, {u : ℝ | enatQuantile ν u ≤ (T : ℕ∞)}) :=
      MeasurableSet.iUnion fun T ↦
        (measurable_enatQuantile ν) (DiscreteMeasurableSpace.forall_measurableSet (Iic (T : ℕ∞)))
    have hm_z : MeasurableSet (⋃ T : ℕ, Set.Iic (T : ℕ∞)) :=
      DiscreteMeasurableSpace.forall_measurableSet _
    have hmon_q : Monotone (fun T : ℕ ↦ {u : ℝ | enatQuantile ν u ≤ (T : ℕ∞)}) :=
      fun _ _ hij u (hu : enatQuantile ν u ≤ _) ↦ hu.trans (Nat.cast_le.mpr hij)
    have hmon_z : Monotone (fun T : ℕ ↦ Set.Iic (T : ℕ∞)) :=
      fun _ _ hij ↦ Iic_subset_Iic.mpr (Nat.cast_le.mpr hij)
    have heq_un : lam (⋃ T : ℕ, {u : ℝ | enatQuantile ν u ≤ (T : ℕ∞)}) =
        ν (⋃ T : ℕ, Set.Iic (T : ℕ∞)) := by
      rw [hmon_q.measure_iUnion, hmon_z.measure_iUnion]; exact iSup_congr hcdf
    rw [hun_q, measure_compl hm_u ((measure_mono (subset_univ _)).trans_lt
        (by rw [hlam_univ]; exact ENNReal.one_lt_top)).ne, hlam_univ, heq_un,
      hun_ν, measure_compl hm_z (measure_ne_top ν _), measure_univ]
  | coe n =>
    rcases n with _ | n
    · have h1 : enatQuantile ν ⁻¹' ({((0 : ℕ) : ℕ∞)} : Set ℕ∞) =
          {u : ℝ | enatQuantile ν u ≤ ((0 : ℕ) : ℕ∞)} := by ext u; simp [nonpos_iff_eq_zero]
      have h2 : ({((0 : ℕ) : ℕ∞)} : Set ℕ∞) = Set.Iic ((0 : ℕ) : ℕ∞) := by
        ext z; simp [nonpos_iff_eq_zero]
      rw [h1, hcdf 0, h2]
    · have h1 : enatQuantile ν ⁻¹' ({((n + 1 : ℕ) : ℕ∞)} : Set ℕ∞) =
          {u : ℝ | enatQuantile ν u ≤ ((n + 1 : ℕ) : ℕ∞)} \
            {u : ℝ | enatQuantile ν u ≤ (n : ℕ∞)} := by
        ext u; simp only [mem_preimage, mem_singleton_iff, mem_sdiff, mem_ofPred_eq]
        cases h : enatQuantile ν u with
        | top => exact ⟨fun h0 ↦ absurd h0.symm (ENat.natCast_ne_top _),
            fun ⟨hl, _⟩ ↦ absurd (top_le_iff.mp hl) (ENat.natCast_ne_top _)⟩
        | coe m => simp only [ENat.natCast_inj, Nat.cast_le]; omega
      have h2 : ({((n + 1 : ℕ) : ℕ∞)} : Set ℕ∞) =
          Set.Iic ((n + 1 : ℕ) : ℕ∞) \ Set.Iic (n : ℕ∞) := by
        ext z; simp only [mem_singleton_iff, mem_sdiff, mem_Iic]
        cases z with
        | top => exact ⟨fun h0 ↦ absurd h0.symm (ENat.natCast_ne_top _),
            fun ⟨hl, _⟩ ↦ absurd (top_le_iff.mp hl) (ENat.natCast_ne_top _)⟩
        | coe m => simp only [ENat.natCast_inj, Nat.cast_le]; omega
      have hm_n : MeasurableSet {u : ℝ | enatQuantile ν u ≤ (n : ℕ∞)} :=
        (measurable_enatQuantile ν) (DiscreteMeasurableSpace.forall_measurableSet (Iic (n : ℕ∞)))
      have hsub_q : {u : ℝ | enatQuantile ν u ≤ (n : ℕ∞)} ⊆
          {u : ℝ | enatQuantile ν u ≤ ((n + 1 : ℕ) : ℕ∞)} :=
        fun u (hu : enatQuantile ν u ≤ (n : ℕ∞)) ↦ hu.trans (Nat.cast_le.mpr (Nat.le_succ n))
      rw [h1, measure_sdiff hsub_q hm_n.nullMeasurableSet
          (by rw [hcdf n]; exact measure_ne_top ν _),
        hcdf (n + 1), hcdf n, h2,
        measure_sdiff (Iic_subset_Iic.mpr (Nat.cast_le.mpr (Nat.le_succ n)))
          (DiscreteMeasurableSpace.forall_measurableSet (Iic (n : ℕ∞))).nullMeasurableSet
          (measure_ne_top ν _)]

private noncomputable def condMeasure {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (S : Set Ω) : Measure Ω :=
  if μ S = 0 then μ else (μ S)⁻¹ • μ.restrict S

private lemma condMeasure_spec {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {S : Set Ω} (hS : MeasurableSet S) :
    IsProbabilityMeasure (condMeasure μ S) ∧
      (∀ {E : Set Ω}, MeasurableSet E → μ S * condMeasure μ S E = μ (E ∩ S)) ∧
      (μ S ≠ 0 → condMeasure μ S Sᶜ = 0) := by
  refine ⟨⟨?_⟩, fun {E} hE ↦ ?_, fun hne ↦ ?_⟩
  · dsimp only [condMeasure]; split_ifs with h0
    · exact measure_univ
    · rw [smul_apply, Measure.restrict_apply_univ, smul_eq_mul,
        ENNReal.inv_mul_cancel h0 (measure_ne_top μ _)]
  · dsimp only [condMeasure]; split_ifs with h0
    · rw [h0, zero_mul]
      exact (le_antisymm ((measure_mono inter_subset_right).trans_eq h0) zero_le).symm
    · rw [smul_apply, Measure.restrict_apply hE, smul_eq_mul, ← mul_assoc,
        ENNReal.mul_inv_cancel h0 (measure_ne_top μ _), one_mul]
  · dsimp only [condMeasure]; rw [ite_eq_right hne, smul_apply, Measure.restrict_apply hS.compl,
      compl_inter_self, measure_empty, smul_zero]

/-- Explicit coupling lifting CDF domination `∀ T : ℕ, μ₁ {f₁ ≤ T} ≤ μ₂ {f₂ ≤ T}` of
`ℕ∞`-valued measurable functions on arbitrary probability spaces to a probability measure `π`
on `Ω₁ × Ω₂` with marginals `μ₁`, `μ₂` and `π {q | f₂ q.2 ≤ f₁ q.1} = 1`. -/
theorem exists_enat_coupling_of_cdf_le {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    (μ₁ : Measure Ω₁) [IsProbabilityMeasure μ₁] (μ₂ : Measure Ω₂) [IsProbabilityMeasure μ₂]
    {f₁ : Ω₁ → ℕ∞} (hf₁ : Measurable f₁) {f₂ : Ω₂ → ℕ∞} (hf₂ : Measurable f₂)
    (hdom : ∀ T : ℕ, μ₁ {x | f₁ x ≤ (T : ℕ∞)} ≤ μ₂ {y | f₂ y ≤ (T : ℕ∞)}) :
    ∃ π : Measure (Ω₁ × Ω₂), IsProbabilityMeasure π ∧
      π.map Prod.fst = μ₁ ∧ π.map Prod.snd = μ₂ ∧
      π {q : Ω₁ × Ω₂ | f₂ q.2 ≤ f₁ q.1} = 1 := by
  let ν₁ : Measure ℕ∞ := μ₁.map f₁; let ν₂ : Measure ℕ∞ := μ₂.map f₂
  have _ : IsProbabilityMeasure ν₁ :=
    ⟨by rw [Measure.map_apply hf₁ MeasurableSet.univ, preimage_univ, measure_univ]⟩
  have _ : IsProbabilityMeasure ν₂ :=
    ⟨by rw [Measure.map_apply hf₂ MeasurableSet.univ, preimage_univ, measure_univ]⟩
  have hν_dom : ∀ T : ℕ, ν₁ (Set.Iic (T : ℕ∞)) ≤ ν₂ (Set.Iic (T : ℕ∞)) := fun T ↦ by
    rw [Measure.map_apply hf₁ (DiscreteMeasurableSpace.forall_measurableSet (Iic (T : ℕ∞))),
      Measure.map_apply hf₂ (DiscreteMeasurableSpace.forall_measurableSet (Iic (T : ℕ∞)))]
    exact hdom T
  let lam := volume.restrict (Ioc (0 : ℝ) 1)
  let q₁ := enatQuantile ν₁; let q₂ := enatQuantile ν₂
  have hq₁_m : Measurable q₁ := measurable_enatQuantile ν₁
  have hq₂_m : Measurable q₂ := measurable_enatQuantile ν₂
  let w (a b : ℕ∞) : ℝ≥0∞ := lam ({u | q₁ u = a} ∩ {u | q₂ u = b})
  have hw_anti : ∀ a b : ℕ∞, ¬(b ≤ a) → w a b = 0 := fun a b hnot ↦ by
    have hempty : {u | q₁ u = a} ∩ {u | q₂ u = b} = ∅ := by
      ext u; simp only [mem_inter_iff, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and]
      intro ha hb; exact hnot (hb ▸ ha ▸ enatQuantile_anti hν_dom u)
    dsimp only [w]; rw [hempty, measure_empty]
  have hw_sum_b : ∀ a : ℕ∞, (∑' b : ℕ∞, w a b) = μ₁ (f₁ ⁻¹' {a}) := fun a ↦ by
    have hun : (⋃ b : ℕ∞, {u | q₁ u = a} ∩ {u | q₂ u = b}) = q₁ ⁻¹' {a} := by ext u; simp
    have hdisj : Pairwise (Function.onFun Disjoint fun b : ℕ∞ ↦ {u | q₁ u = a} ∩ {u | q₂ u = b}) :=
      fun _ _ hne ↦ Set.disjoint_left.mpr fun _ ⟨_, hb₁⟩ ⟨_, hb₂⟩ ↦ hne (hb₁.symm.trans hb₂)
    have hm : ∀ b : ℕ∞, MeasurableSet ({u | q₁ u = a} ∩ {u | q₂ u = b}) := fun b ↦
      (hq₁_m (measurableSet_singleton a)).inter (hq₂_m (measurableSet_singleton b))
    rw [← measure_iUnion hdisj hm, hun, unitLebesgue_preimage_enatQuantile ν₁ a,
      Measure.map_apply hf₁ (measurableSet_singleton a)]
  have hw_sum_a : ∀ b : ℕ∞, (∑' a : ℕ∞, w a b) = μ₂ (f₂ ⁻¹' {b}) := fun b ↦ by
    have hun : (⋃ a : ℕ∞, {u | q₁ u = a} ∩ {u | q₂ u = b}) = q₂ ⁻¹' {b} := by ext u; simp
    have hdisj : Pairwise (Function.onFun Disjoint fun a : ℕ∞ ↦ {u | q₁ u = a} ∩ {u | q₂ u = b}) :=
      fun _ _ hne ↦ Set.disjoint_left.mpr fun _ ⟨ha₁, _⟩ ⟨ha₂, _⟩ ↦ hne (ha₁.symm.trans ha₂)
    have hm : ∀ a : ℕ∞, MeasurableSet ({u | q₁ u = a} ∩ {u | q₂ u = b}) := fun a ↦
      (hq₁_m (measurableSet_singleton a)).inter (hq₂_m (measurableSet_singleton b))
    rw [← measure_iUnion hdisj hm, hun, unitLebesgue_preimage_enatQuantile ν₂ b,
      Measure.map_apply hf₂ (measurableSet_singleton b)]
  have hc₁ := fun a : ℕ∞ ↦ condMeasure_spec μ₁ (hf₁ (measurableSet_singleton a))
  have hc₂ := fun b : ℕ∞ ↦ condMeasure_spec μ₂ (hf₂ (measurableSet_singleton b))
  let π : Measure (Ω₁ × Ω₂) := Measure.sum fun p : ℕ∞ × ℕ∞ ↦
    w p.1 p.2 • @Measure.prod _ _ _ _ (condMeasure μ₁ (f₁ ⁻¹' {p.1}))
      (condMeasure μ₂ (f₂ ⁻¹' {p.2}))
  have hfst : π.map Prod.fst = μ₁ := Measure.ext fun E hE ↦ by
    rw [Measure.map_apply measurable_fst hE, Measure.sum_apply _ (measurable_fst hE)]
    have hterm : ∀ p : ℕ∞ × ℕ∞,
        (w p.1 p.2 • (condMeasure μ₁ (f₁ ⁻¹' {p.1})).prod
          (condMeasure μ₂ (f₂ ⁻¹' {p.2}))) (Prod.fst ⁻¹' E) =
          w p.1 p.2 * condMeasure μ₁ (f₁ ⁻¹' {p.1}) E := fun ⟨a, b⟩ ↦ by
      have _ := (hc₁ a).1; have _ := (hc₂ b).1
      rw [show Prod.fst ⁻¹' E = E ×ˢ (univ : Set Ω₂) by ext; simp, smul_apply,
        Measure.prod_prod, measure_univ, mul_one, smul_eq_mul]
    simp_rw [hterm]; rw [tsum_prod']; simp_rw [ENNReal.tsum_mul_right, hw_sum_b, (hc₁ _).2.1 hE]
    have hdisj : Pairwise (Function.onFun Disjoint fun a : ℕ∞ ↦ E ∩ f₁ ⁻¹' {a}) :=
      fun _ _ hne ↦ Set.disjoint_left.mpr fun _ ⟨_, ha₁⟩ ⟨_, ha₂⟩ ↦ hne (ha₁.symm.trans ha₂)
    rw [← measure_iUnion hdisj fun a ↦ hE.inter (hf₁ (measurableSet_singleton a)),
      show (⋃ a : ℕ∞, E ∩ f₁ ⁻¹' {a}) = E by ext; simp]
  have hsnd : π.map Prod.snd = μ₂ := Measure.ext fun F hF ↦ by
    rw [Measure.map_apply measurable_snd hF, Measure.sum_apply _ (measurable_snd hF)]
    have hterm : ∀ p : ℕ∞ × ℕ∞,
        (w p.1 p.2 • (condMeasure μ₁ (f₁ ⁻¹' {p.1})).prod
          (condMeasure μ₂ (f₂ ⁻¹' {p.2}))) (Prod.snd ⁻¹' F) =
          w p.1 p.2 * condMeasure μ₂ (f₂ ⁻¹' {p.2}) F := fun ⟨a, b⟩ ↦ by
      have _ := (hc₁ a).1; have _ := (hc₂ b).1
      rw [show Prod.snd ⁻¹' F = (univ : Set Ω₁) ×ˢ F by ext; simp, smul_apply,
        Measure.prod_prod, measure_univ, one_mul, smul_eq_mul]
    simp_rw [hterm]; rw [tsum_prod', tsum_comm]
    simp_rw [ENNReal.tsum_mul_right, hw_sum_a, (hc₂ _).2.1 hF]
    have hdisj : Pairwise (Function.onFun Disjoint fun b : ℕ∞ ↦ F ∩ f₂ ⁻¹' {b}) :=
      fun _ _ hne ↦ Set.disjoint_left.mpr fun _ ⟨_, hb₁⟩ ⟨_, hb₂⟩ ↦ hne (hb₁.symm.trans hb₂)
    rw [← measure_iUnion hdisj fun b ↦ hF.inter (hf₂ (measurableSet_singleton b)),
      show (⋃ b : ℕ∞, F ∩ f₂ ⁻¹' {b}) = F by ext; simp]
  have hprobπ : IsProbabilityMeasure π := ⟨by
    have h1 := congrArg (fun m : Measure Ω₁ ↦ m univ) hfst
    rw [Measure.map_apply measurable_fst MeasurableSet.univ, preimage_univ] at h1
    exact h1.trans measure_univ⟩
  let Good : Set (Ω₁ × Ω₂) := {q | f₂ q.2 ≤ f₁ q.1}
  have hGood_m : MeasurableSet Good := by
    rw [show Good = ⋃ (a : ℕ∞) (b : ℕ∞) (_ : b ≤ a), (f₁ ⁻¹' {a}) ×ˢ (f₂ ⁻¹' {b}) by
      ext ⟨x, y⟩; simp only [Good, mem_ofPred_eq, mem_iUnion, mem_prod, mem_preimage,
        mem_singleton_iff, exists_prop]
      exact ⟨fun h ↦ ⟨f₁ x, f₂ y, h, rfl, rfl⟩, fun ⟨a, b, hle, ha, hb⟩ ↦ hb ▸ ha ▸ hle⟩]
    exact MeasurableSet.iUnion fun a ↦ MeasurableSet.iUnion fun b ↦ MeasurableSet.iUnion fun _ ↦
      (hf₁ (measurableSet_singleton a)).prod (hf₂ (measurableSet_singleton b))
  have hcompl_zero : π Goodᶜ = 0 := by
    rw [Measure.sum_apply _ hGood_m.compl, tsum_eq_zero_iff]; rintro ⟨a, b⟩
    have _ := (hc₁ a).1; have _ := (hc₂ b).1
    rw [smul_apply, smul_eq_mul]
    by_cases hba : b ≤ a
    · by_cases hw0 : w a b = 0
      · rw [hw0, zero_mul]
      · have ha0 : μ₁ (f₁ ⁻¹' {a}) ≠ 0 := fun h0 ↦ hw0 <| le_antisymm
          ((le_tsum (fun b' ↦ w a b') b).trans_eq ((hw_sum_b a).trans h0)) zero_le
        have hb0 : μ₂ (f₂ ⁻¹' {b}) ≠ 0 := fun h0 ↦ hw0 <| le_antisymm
          ((le_tsum (fun a' ↦ w a' b) a).trans_eq ((hw_sum_a b).trans h0)) zero_le
        have hsub : Goodᶜ ⊆ ((f₁ ⁻¹' {a})ᶜ ×ˢ (univ : Set Ω₂)) ∪
            ((univ : Set Ω₁) ×ˢ (f₂ ⁻¹' {b})ᶜ) := fun ⟨x, y⟩ hnot ↦ by
          by_cases hx : x ∈ f₁ ⁻¹' {a}
          · right; refine ⟨trivial, fun hy ↦ hnot ?_⟩
            change f₂ y ≤ f₁ x; rw [mem_preimage, mem_singleton_iff] at hx hy
            exact hy.trans_le (hba.trans_eq hx.symm)
          · exact Or.inl ⟨hx, trivial⟩
        have hp_zero :
            ((condMeasure μ₁ (f₁ ⁻¹' {a})).prod (condMeasure μ₂ (f₂ ⁻¹' {b}))) Goodᶜ = 0 :=
          le_antisymm (((measure_mono hsub).trans (measure_union_le _ _)).trans_eq
            (by rw [Measure.prod_prod, Measure.prod_prod, (hc₁ a).2.2 ha0, (hc₂ b).2.2 hb0,
              zero_mul, mul_zero, add_zero])) zero_le
        rw [hp_zero, mul_zero]
    · rw [hw_anti a b hba, zero_mul]
  have hGood_one : π Good = 1 := by
    rw [← compl_compl Good, measure_compl hGood_m.compl (measure_ne_top π _), hcompl_zero,
      tsub_zero, measure_univ]
  exact ⟨π, hprobπ, hfst, hsnd, hGood_one⟩

/-- **Proposition 4.14 (`arXiv:1709.10506`, `\label{prop:coupling}`)**: for any BGRW state `s₀`,
any `0 ≤ p ≤ 1`, and any vertex `y ∈ s₀.verts` at distance `ℓ := s₀.distNat y s₀.posNat ≥ 1`,
there exists a coupling `π` of `bgrwStateLaw s₀ p` and
`loopLaw ℓ p (backboneTransform s₀ hy) (Fin.last ℓ)` such that `π(η^loop_0 ≤ η_y) = 1`. -/
theorem exists_bgrw_loop_coupling (s₀ : BGRWState) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {y : ℕ} (hy : y ∈ s₀.verts) (hℓ : 1 ≤ s₀.distNat y s₀.posNat) :
    ∃ π : Measure ((ℕ → BGRWState) × (ℕ → LoopState (s₀.distNat y s₀.posNat))),
      IsProbabilityMeasure π ∧ π.map Prod.fst = bgrwStateLaw s₀ p ∧
      π.map Prod.snd = loopLaw (s₀.distNat y s₀.posNat) p (backboneTransform s₀ hy)
        (Fin.last (s₀.distNat y s₀.posNat)) ∧
      π {q | etaLoopZero q.2 ≤ etaHit y q.1} = 1 :=
  exists_enat_coupling_of_cdf_le (bgrwStateLaw s₀ p)
    (loopLaw (s₀.distNat y s₀.posNat) p (backboneTransform s₀ hy)
      (Fin.last (s₀.distNat y s₀.posNat)))
    (measurable_etaHit y) (measurable_etaLoopZero _)
    (bgrwStateLaw_etaHit_le_loopLaw_backboneTransform hy hℓ hp0 hp1)

/-- **Proposition 4.14 (`arXiv:1709.10506`, `\label{prop:coupling}`)**, ancestor formulation:
if `y` is an ancestor of `s₀.posNat` with respect to `root` and `y ≠ s₀.posNat`, there exists a
coupling `π` of `bgrwStateLaw s₀ p` and `loopLaw ℓ p (backboneTransform s₀ hy) (Fin.last ℓ)`
such that `π(η^loop_0 ≤ η_y) = 1`. -/
theorem exists_bgrw_loop_coupling_of_isAncestor (s₀ : BGRWState) {p : ℝ} (hp0 : 0 ≤ p)
    (hp1 : p ≤ 1) {root y : ℕ} (hanc : s₀.IsAncestor root y s₀.posNat) (hy_ne : y ≠ s₀.posNat) :
    ∃ π : Measure ((ℕ → BGRWState) × (ℕ → LoopState (s₀.distNat y s₀.posNat))),
      IsProbabilityMeasure π ∧ π.map Prod.fst = bgrwStateLaw s₀ p ∧
      π.map Prod.snd = loopLaw (s₀.distNat y s₀.posNat) p (backboneTransform s₀ hanc.2.1)
        (Fin.last (s₀.distNat y s₀.posNat)) ∧
      π {q | etaLoopZero q.2 ≤ etaHit y q.1} = 1 :=
  exists_bgrw_loop_coupling s₀ hp0 hp1 hanc.2.1 <| Nat.pos_of_ne_zero fun h0 ↦
    hy_ne ((s₀.distNat_eq_zero_iff hanc.2.1 s₀.posNat_mem_verts).mp h0)

end Coupling

/-! ### 4. Stretched-exponential hitting-time bound for `η_y` (Corollary 4.2) -/

section Corollary42

/-- **Corollary 4.2 (`arXiv:1709.10506`, `\label{cor:etaybound}`)**: uniformly for `p ∈ [p₀, 1]`
(`0 < p₀ ≤ 1`), there exists `C > 0` depending only on `p₀` such that for every `s₀ : BGRWState`
and every `y ∈ s₀.verts` with `ℓ := s₀.distNat y s₀.posNat ≥ 1`,
`ℙ_{s₀, p}(η_y ≤ e^{√ℓ}) ≤ C / √ℓ`. -/
theorem exists_bgrwStateLaw_etaHit_le_exp_sqrt_le_uniform {p₀ : ℝ} (hp₀ : 0 < p₀) (hp₁ : p₀ ≤ 1) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (s₀ : BGRWState) {y : ℕ}, y ∈ s₀.verts → 1 ≤ s₀.distNat y s₀.posNat →
        ∀ {p : ℝ}, p₀ ≤ p → p ≤ 1 →
          (bgrwStateLaw s₀ p).real
              {ω | ENat.toENNReal (etaHit y ω) ≤
                ENNReal.ofReal (Real.exp (Real.sqrt (s₀.distNat y s₀.posNat : ℝ)))} ≤
            C / Real.sqrt (s₀.distNat y s₀.posNat : ℝ) := by
  obtain ⟨c₁, c₂, hc₁, _, hlem⟩ := exists_loopLaw_etaLoopZero_le_exp_le_uniform hp₀ hp₁
  let N₂ : ℕ := ⌈c₂⌉₊; let C : ℝ := max 1 (2 * (N₂ : ℝ) + 1 / c₁)
  refine ⟨C, by positivity, fun s₀ {y} hy hℓ {p} hp_ge hp1 ↦ ?_⟩
  have hp0 : 0 ≤ p := (hp₀.trans_le hp_ge).le; let ℓ := s₀.distNat y s₀.posNat
  change (bgrwStateLaw s₀ p).real
      {ω | ENat.toENNReal (etaHit y ω) ≤ ENNReal.ofReal (Real.exp (Real.sqrt (ℓ : ℝ)))} ≤
    C / Real.sqrt (ℓ : ℝ)
  rcases eq_or_lt_of_le hℓ with hℓ1 | hℓ2
  · have hℓ_r : (ℓ : ℝ) = 1 := by exact_mod_cast hℓ1.symm
    rw [hℓ_r, Real.sqrt_one, div_one]
    exact ((ENNReal.toReal_mono ENNReal.one_ne_top prob_le_one).trans_eq
      ENNReal.toReal_one).trans (le_max_left _ _)
  · let ℓ' : ℕ := ℓ - 1; have hℓ'1 : 1 ≤ ℓ' := by omega
    let v := geodesicPath s₀ hy; have hv : IsTreePath s₀ v := isTreePath_geodesicPath s₀ hy
    let v' : Fin (ℓ' + 1) → ℕ := fun j ↦ v ⟨j.1, by omega⟩
    have hv' : IsTreePath s₀ v' :=
      ⟨fun j ↦ hv.mem ⟨j.1, by omega⟩,
       fun a b hab ↦ Fin.ext (by have := congrArg Fin.val (hv.inj hab); exact this),
       fun j ↦ hv.adj ⟨j.1, by omega⟩⟩
    have hv'0 : v' 0 = y := geodesicPath_zero s₀ hy
    have hpos_v : s₀.posNat = v (Fin.last ℓ) := (geodesicPath_last s₀ hy).symm
    have hproj' : pathProj s₀ v' s₀.posNat = Fin.last ℓ' := by
      rw [pathProj_eq_iff hv' s₀.posNat_mem_verts]; intro j
      have hd1 := hv.distNat_eq (Fin.last ℓ) ⟨j.1, by omega⟩
      have hd2 := hv.distNat_eq (Fin.last ℓ) ⟨ℓ', by omega⟩
      rw [← hpos_v] at hd1 hd2
      change s₀.distNat s₀.posNat (v ⟨j.1, _⟩) =
        s₀.distNat s₀.posNat (v ⟨ℓ', _⟩) + max (ℓ' - j.1) (j.1 - ℓ')
      rw [hd1, hd2]; simp only [Fin.val_last]; have := Nat.lt_succ_iff.mp j.2; omega
    have hBack' : (pathBackbone s₀ v').IsBackbone := by
      rw [PreBackbone.isBackbone_iff, pathBackbone_loops]
      have hadj_last : s₀.adjNat (v' (Fin.last ℓ')) s₀.posNat := by
        have ha : s₀.adjNat (v ⟨ℓ', by omega⟩) (v (Fin.last ℓ)) := by
          convert hv.adj ⟨ℓ - 1, by omega⟩ using 2
          · exact Fin.ext rfl
          · exact Fin.ext (by simp; omega)
        rwa [← hpos_v] at ha
      have hnot_im : s₀.posNat ∉ Finset.univ.image v' := by
        simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]; intro j hj
        have hidx := congrArg Fin.val (hv.inj (hj.trans hpos_v))
        simp only [Fin.val_last] at hidx; have := j.2; omega
      exact Finset.card_pos.mpr
        ⟨s₀.posNat, Finset.mem_sdiff.mpr ⟨s₀.mem_neighborFinsetNat.mpr hadj_last, hnot_im⟩⟩
    let K : ℕ := ⌈Real.sqrt (ℓ : ℝ)⌉₊; let T : ℕ := ⌊Real.exp (Real.sqrt (ℓ : ℝ))⌋₊
    have hK_ge : Real.sqrt (ℓ : ℝ) ≤ (K : ℝ) := Nat.le_ceil _
    have hsqrt_pos : 0 < Real.sqrt (ℓ : ℝ) := by positivity
    have hK_le : (K : ℝ) ≤ 2 * Real.sqrt (ℓ : ℝ) := by
      have : 1 ≤ Real.sqrt (ℓ : ℝ) := Real.sqrt_one ▸ Real.sqrt_le_sqrt (by exact_mod_cast hℓ)
      linarith [Nat.ceil_lt_add_one hsqrt_pos.le]
    have hev_bgrw : {ω : ℕ → BGRWState |
        ENat.toENNReal (etaHit y ω) ≤ ENNReal.ofReal (Real.exp (Real.sqrt (ℓ : ℝ)))} =
        {ω | etaHit (v' 0) ω ≤ (T : ℕ∞)} := by
      rw [hv'0]; ext ω; dsimp only [T]
      simp only [mem_ofPred_eq, etaHit_toENNReal_le_ofReal_iff (Real.exp_pos _).le,
        etaHit_le_floor_iff (Real.exp_pos _).le]
    have hdom_T := bgrwStateLaw_etaHit_le_loopLaw_etaLoopZero hℓ'1 hp0 hp1 T s₀ v' hv'
      (Fin.last ℓ') (by simp; omega) hproj'
    have hsub_loop : {ξ : ℕ → LoopState ℓ' | etaLoopZero ξ ≤ (T : ℕ∞)} ⊆
        {ξ | ENat.toENNReal (etaLoopZero ξ) ≤ ENNReal.ofReal (Real.exp (K : ℝ))} := by
      intro ξ (hξ : etaLoopZero ξ ≤ (T : ℕ∞))
      change ENat.toENNReal (etaLoopZero ξ) ≤ ENNReal.ofReal (Real.exp (K : ℝ))
      rw [etaLoopZero_toENNReal_le_ofReal_iff (Real.exp_pos _).le]
      obtain ⟨t, ht1, htT, ht0⟩ := (etaLoopZero_le_floor_iff (Real.exp_pos _).le).mp hξ
      exact ⟨t, ht1, htT.trans (Real.exp_le_exp.mpr hK_ge), ht0⟩
    have hreal_le : (bgrwStateLaw s₀ p).real
          {ω | ENat.toENNReal (etaHit y ω) ≤ ENNReal.ofReal (Real.exp (Real.sqrt (ℓ : ℝ)))} ≤
        (loopLaw ℓ' p (pathBackbone s₀ v') (Fin.last ℓ')).real
          {ξ | ENat.toENNReal (etaLoopZero ξ) ≤ ENNReal.ofReal (Real.exp (K : ℝ))} := by
      rw [hev_bgrw]
      exact ENNReal.toReal_mono (measure_ne_top _ _) (hdom_T.trans (measure_mono hsub_loop))
    refine (hreal_le.trans (hlem hℓ'1 hp_ge hp1 (pathBackbone s₀ v') hBack' K)).trans ?_
    let u : ℝ := 1 - 1 / (2 * (ℓ' : ℝ))
    have hu_pos : 0 < u := by
      have hle : 1 / (2 * (ℓ' : ℝ)) ≤ 1 / 2 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        linarith [show (1 : ℝ) ≤ ℓ' by exact_mod_cast hℓ'1]
      dsimp only [u]; linarith
    have hu_le1 : u ≤ 1 := sub_le_self _ (by positivity)
    have hterm1 : 1 - u ^ (c₂ * (K : ℝ)) ≤ 2 * (N₂ : ℝ) / Real.sqrt (ℓ : ℝ) := by
      have hexp_le : c₂ * (K : ℝ) ≤ ((N₂ * K : ℕ) : ℝ) := by
        push_cast; exact mul_le_mul_of_nonneg_right (Nat.le_ceil c₂) (Nat.cast_nonneg K)
      have hrpow : u ^ (N₂ * K) ≤ u ^ (c₂ * (K : ℝ)) :=
        Real.rpow_natCast u (N₂ * K) ▸ Real.rpow_le_rpow_of_exponent_ge hu_pos hu_le1 hexp_le
      have hbern : 1 - ((N₂ * K : ℕ) : ℝ) / (2 * (ℓ' : ℝ)) ≤ u ^ (N₂ * K) := by
        simpa [u, sub_eq_add_neg, div_eq_mul_inv, mul_comm] using
          one_add_mul_le_pow (show -2 ≤ -(1 / (2 * (ℓ' : ℝ))) by linarith) (N₂ * K)
      have h1 : 1 - u ^ (c₂ * (K : ℝ)) ≤ ((N₂ : ℝ) * (K : ℝ)) / (2 * (ℓ' : ℝ)) := by
        push_cast at hbern; linarith
      have h2 : ((N₂ : ℝ) * (K : ℝ)) / (2 * (ℓ' : ℝ)) ≤ ((N₂ : ℝ) * (K : ℝ)) / (ℓ : ℝ) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity)
          (by exact_mod_cast (show ℓ ≤ 2 * ℓ' by omega))
      refine (h1.trans h2).trans ?_
      rw [div_le_div_iff₀ (by positivity) hsqrt_pos]
      have hm1 : (N₂ : ℝ) * (K : ℝ) * Real.sqrt (ℓ : ℝ) ≤
          (N₂ : ℝ) * (2 * Real.sqrt (ℓ : ℝ)) * Real.sqrt (ℓ : ℝ) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hK_le (Nat.cast_nonneg N₂)) hsqrt_pos.le
      have hm2 : (N₂ : ℝ) * (2 * Real.sqrt (ℓ : ℝ)) * Real.sqrt (ℓ : ℝ) = 2 * (N₂ : ℝ) * ℓ := by
        rw [show (N₂ : ℝ) * (2 * Real.sqrt (ℓ : ℝ)) * Real.sqrt (ℓ : ℝ) =
          2 * (N₂ : ℝ) * (Real.sqrt (ℓ : ℝ) * Real.sqrt (ℓ : ℝ)) by ring,
          Real.mul_self_sqrt (Nat.cast_nonneg ℓ)]
      linarith
    have hterm2 : Real.exp (-c₁ * (K : ℝ)) ≤ (1 / c₁) / Real.sqrt (ℓ : ℝ) := by
      have hexp_ge : c₁ * Real.sqrt (ℓ : ℝ) ≤ Real.exp (c₁ * (K : ℝ)) :=
        (show c₁ * Real.sqrt (ℓ : ℝ) ≤ c₁ * (K : ℝ) + 1 by
          nlinarith [mul_le_mul_of_nonneg_left hK_ge hc₁.le]).trans
          (Real.add_one_le_exp (c₁ * (K : ℝ)))
      rw [show -c₁ * (K : ℝ) = -(c₁ * (K : ℝ)) by ring, Real.exp_neg,
        show (1 / c₁) / Real.sqrt (ℓ : ℝ) = (c₁ * Real.sqrt (ℓ : ℝ))⁻¹ by field_simp [hc₁.ne']]
      exact inv_anti₀ (by positivity) hexp_ge
    calc 1 - u ^ (c₂ * (K : ℝ)) + Real.exp (-c₁ * (K : ℝ))
      _ ≤ 2 * (N₂ : ℝ) / Real.sqrt (ℓ : ℝ) + (1 / c₁) / Real.sqrt (ℓ : ℝ) :=
          add_le_add hterm1 hterm2
      _ = (2 * (N₂ : ℝ) + 1 / c₁) / Real.sqrt (ℓ : ℝ) := by ring
      _ ≤ C / Real.sqrt (ℓ : ℝ) := div_le_div_of_nonneg_right (le_max_right _ _) hsqrt_pos.le

/-- **Corollary 4.2 (`arXiv:1709.10506`, `\label{cor:etaybound}`)**, fixed-`p` form. -/
theorem exists_bgrwStateLaw_etaHit_le_exp_sqrt_le {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (s₀ : BGRWState) {y : ℕ}, y ∈ s₀.verts → 1 ≤ s₀.distNat y s₀.posNat →
        (bgrwStateLaw s₀ p).real
            {ω | ENat.toENNReal (etaHit y ω) ≤
              ENNReal.ofReal (Real.exp (Real.sqrt (s₀.distNat y s₀.posNat : ℝ)))} ≤
          C / Real.sqrt (s₀.distNat y s₀.posNat : ℝ) := by
  obtain ⟨C, hC, h⟩ := exists_bgrwStateLaw_etaHit_le_exp_sqrt_le_uniform hp0 hp1
  exact ⟨C, hC, fun s₀ {_} hy hℓ ↦ h s₀ hy hℓ le_rfl hp1⟩

/-- **Corollary 4.2 (`arXiv:1709.10506`, `\label{cor:etaybound}`)**, ancestor and trajectory
witness form. -/
theorem exists_bgrwStateLaw_etaHit_le_exp_sqrt_le_of_isAncestor {p : ℝ} (hp0 : 0 < p)
    (hp1 : p ≤ 1) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (s₀ : BGRWState) {root y ℓ : ℕ}, s₀.IsAncestor root y s₀.posNat →
        s₀.distNat y s₀.posNat = ℓ → 1 ≤ ℓ →
        (bgrwStateLaw s₀ p).real
            {ω | ∃ n : ℕ, 1 ≤ n ∧ (n : ℝ) ≤ Real.exp (Real.sqrt (ℓ : ℝ)) ∧ (ω n).posNat = y} ≤
          C / Real.sqrt (ℓ : ℝ) := by
  obtain ⟨C, hC, h⟩ := exists_bgrwStateLaw_etaHit_le_exp_sqrt_le hp0 hp1
  refine ⟨C, hC, fun s₀ {_ y ℓ} hanc hdist hℓ ↦ ?_⟩
  have heq : {ω : ℕ → BGRWState |
      ∃ n : ℕ, 1 ≤ n ∧ (n : ℝ) ≤ Real.exp (Real.sqrt (ℓ : ℝ)) ∧ (ω n).posNat = y} =
      {ω | ENat.toENNReal (etaHit y ω) ≤
        ENNReal.ofReal (Real.exp (Real.sqrt (s₀.distNat y s₀.posNat : ℝ)))} := by
    rw [hdist]; ext ω; exact (etaHit_toENNReal_le_ofReal_iff (Real.exp_pos _).le).symm
  rw [heq, ← hdist]; exact h s₀ hanc.2.1 (hdist ▸ hℓ)

end Corollary42

end Papers.arxiv_1709_10506
