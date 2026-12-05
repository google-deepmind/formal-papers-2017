module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. Z. Pashaei, B. Mashayekhy, H. Torabi, M.
   Abdullahi Rashid, "Small Loop Transfer Spaces with Respect to Subgroups of Fundamental
   Groups", arXiv:1704.07408, https://arxiv.org/abs/1704.07408. Public domain dedication under
   CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties
   (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized
   in Lean 4; no endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1704_07408.SmallLoopTransfer

import TauCeti.Topology.Homotopy.TubeNeighborhood

/-!
# Comparison of Whisker and Compact-Open Topologies on Endpoint Spaces and Fibers

This module formalizes the Section 3 topological comparison theorems for relative small loop
transfer spaces (`IsHSLTSpace` and `IsHSLTAt`) under standard Lean axioms: coincidence of
Spanier's whisker topology and the compact-open quotient topology on `EndpointQuotient x₀ H`
(Theorem 3.1), coincidence on the basepoint fiber `p_H⁻¹(x₀)` and coset quotient `π₁(X, x₀) / H`
together with the topological-group structure on `(p_H⁻¹(x₀))^top` and `π₁^qtop / H`
(Corollary 3.2), and the repaired `H`-saturated open-subset correspondence between `π₁^wh` and
`π₁^qtop` (Corollary 3.3).

## Main declarations

* `Papers.arxiv_1704_07408.exists_open_nhds_loop_mapsTo`,
  `Papers.arxiv_1704_07408.exists_tagged_tube`,
  `Papers.arxiv_1704_07408.continuous_trans_loop_trans`: compact-open loop neighborhood,
  tagged partition tube, and loop-conjugation continuity helpers.
* `Papers.arxiv_1704_07408.isHSLTSpace_iff_whiskerTopology_eq_topTopology`,
  `Papers.arxiv_1704_07408.whiskerTopology_eq_topTopology_of_isHSLTSpace`,
  `Papers.arxiv_1704_07408.isHSLTSpace_iff_forall_whiskerTopology_eq_topTopology`,
  `Papers.arxiv_1704_07408.topEndpointSpaceHomeomorphWhisker`: Theorem 3.1 coincidence of the
  whisker and compact-open quotient endpoint topologies.
* `Papers.arxiv_1704_07408.topFiberEquivWhiskerFiber`,
  `Papers.arxiv_1704_07408.instGroupTopFiber`,
  `Papers.arxiv_1704_07408.topFiberMulEquivWhiskerFiber`,
  `Papers.arxiv_1704_07408.toQTopSubgroup`,
  `Papers.arxiv_1704_07408.qtopQuotientMulEquivWhiskerQuotient`,
  `Papers.arxiv_1704_07408.qtopQuotientEquivWhiskerQuotient`,
  `Papers.arxiv_1704_07408.isHSLTAt_iff_isHomeomorph_topFiberEquivWhiskerFiber`,
  `Papers.arxiv_1704_07408.isHSLTAt_iff_isHomeomorph_qtopQuotientEquivWhiskerQuotient`,
  `Papers.arxiv_1704_07408.isTopologicalGroup_qtopQuotient_of_isHSLTAt`,
  `Papers.arxiv_1704_07408.isTopologicalGroup_topFiber_of_isHSLTAt`: Corollary 3.2 full
  fiber and quotient comparison under `IsHSLTAt x₀ H` alone, plus topological-group structures.
* `Papers.arxiv_1704_07408.isOpen_whisker_iff_isOpen_qtop_of_mul_subset`,
  `Papers.arxiv_1704_07408.isOpen_whisker_iff_isOpen_qtop_of_subgroup_le`: repaired
  `H`-saturated Corollary 3.3.

## Source correspondence

* Section 3 (`main.tex`, lines 521–578): Theorem 3.1, Corollary 3.2, and Corollary 3.3, together
  with the Section 2 topological-group remark for `π₁^qtop(X, x₀) / H` (line 342).

## Formalization notes

* Corollary 3.3 (`main.tex`, lines 575–577) omits right `H`-saturation
  (`∀ h ∈ H, ∀ u ∈ U, u * h ∈ U`) of `U ⊆ π₁(X, x₀)` (established in
  `isOpen_whisker_iff_isOpen_qtop_of_mul_subset` and disproved without saturation on `ExampleSpace`
  in `SeparatingExample.lean`).
-/

public section
noncomputable section

open scoped unitInterval
open Set Filter Topology CategoryTheory

namespace Papers.arxiv_1704_07408

/-! ### Compact-open small-loop, tagged-tube, and path-concatenation helpers -/

section Helpers

variable {X : Type*} [TopologicalSpace X]

/-- Any compact-open neighborhood `M` of the constant loop at `x` contains all loops based at `x`
whose ranges lie in a suitable open neighborhood `V` of `x`. -/
theorem exists_open_nhds_loop_mapsTo {x : X} {M : Set (LoopSpace x)}
    (hM : M ∈ 𝓝 (Path.refl x : LoopSpace x)) :
    ∃ V : Set X, IsOpen V ∧ x ∈ V ∧ ∀ β : LoopSpace x, range β ⊆ V → β ∈ M := by
  rw [nhds_induced] at hM
  obtain ⟨N, hN, hNM⟩ := Filter.mem_comap.mp hM
  obtain ⟨S, hS_fin, hS, hSN⟩ := ContinuousMap.mem_nhds_iff.mp hN
  refine ⟨⋂ KU ∈ S, ⋂ (_ : KU.1.Nonempty), KU.2,
    hS_fin.isOpen_biInter fun KU hKU ↦ isOpen_iInter_of_finite fun _ ↦ (hS KU.1 KU.2 hKU).2.1,
    ?_, fun β hβ ↦ hNM <| hSN fun K U hKU t ht ↦ ?_⟩
  · simp only [mem_iInter]
    rintro KU hKU ⟨t, ht⟩
    simpa using (hS KU.1 KU.2 hKU).2.2 ht
  · have hmem := hβ (mem_range_self t)
    simp only [mem_iInter] at hmem
    exact hmem (K, U) hKU ⟨t, ht⟩

/-- Concatenation `β ↦ (η₁.trans β).trans η₂` is continuous on `LoopSpace b`. -/
@[fun_prop] theorem continuous_trans_loop_trans {a b c : X} (η₁ : Path a b) (η₂ : Path b c) :
    Continuous (fun β : LoopSpace b ↦ (η₁.trans β).trans η₂) := by
  fun_prop

private lemma quotient_trans_symm {a b c : X}
    (p : Path.Homotopic.Quotient a b) (q : Path.Homotopic.Quotient b c) :
    (p.trans q).symm = q.symm.trans p.symm :=
  Quotient.inductionOn₂ p q fun p q ↦ by
    change ((Path.Homotopic.Quotient.mk p).trans (Path.Homotopic.Quotient.mk q)).symm =
      (Path.Homotopic.Quotient.mk q).symm.trans (Path.Homotopic.Quotient.mk p).symm
    rw [← Path.Homotopic.Quotient.mk_trans, ← Path.Homotopic.Quotient.mk_symm, Path.trans_symm,
      Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm,
      Path.Homotopic.Quotient.mk_symm]

end Helpers

section TaggedSegment

private def TaggedSegBound {X : Type*} (α : I → X) (O : I → Set X) (δ : I → ℝ) (a b : I) :
    Prop :=
  ∃ (n : ℕ) (t : Fin (n + 1) → I) (s : Fin n → I),
    t 0 = a ∧ t (Fin.last n) = b ∧ Monotone t ∧
    (∀ i : Fin n, (s i = t i.castSucc ∨ s i = t i.succ) ∧
      (t i.succ : ℝ) - t i.castSucc ≤ δ (s i) ∧
      MapsTo α (Icc (t i.castSucc) (t i.succ)) (O (s i)))

private lemma taggedSegBound_trans {X : Type*} {α : I → X} {O : I → Set X} {δ : I → ℝ}
    {a b c : I} (hab : TaggedSegBound α O δ a b) (hbc : TaggedSegBound α O δ b c) :
    TaggedSegBound α O δ a c := by
  rcases hab with ⟨n₁, t₁, s₁, h10, h1n, h1m, h1s⟩
  rcases hbc with ⟨n₂, t₂, s₂, h20, h2n, h2m, h2s⟩
  have hn1 : t₁ (Fin.last n₁) = t₂ 0 := h1n.trans h20.symm
  let t : Fin (n₁ + n₂ + 1) → I := fun j ↦
    if hj : j.1 ≤ n₁ then t₁ ⟨j.1, Nat.lt_succ_of_le hj⟩
    else t₂ ⟨j.1 - n₁, by omega⟩
  let s : Fin (n₁ + n₂) → I := fun i ↦
    if hi : i.1 < n₁ then s₁ ⟨i.1, hi⟩ else s₂ ⟨i.1 - n₁, by omega⟩
  have ht_le : ∀ (m : ℕ) (hm : m ≤ n₁), t ⟨m, by omega⟩ = t₁ ⟨m, Nat.lt_succ_of_le hm⟩ := by
    intro m hm; simp [t, hm]
  have ht_ge : ∀ (m : ℕ) (hm : n₁ ≤ m) (hmn : m < n₁ + n₂ + 1),
      t ⟨m, hmn⟩ = t₂ ⟨m - n₁, by omega⟩ := by
    intro m hm hmn; dsimp [t]; split_ifs with h
    · obtain rfl : m = n₁ := le_antisymm h hm; simpa [Fin.last] using hn1
    · rfl
  refine ⟨n₁ + n₂, t, s, ?_, ?_, ?_, fun i ↦ ?_⟩
  · change t ⟨0, Nat.zero_lt_succ (n₁ + n₂)⟩ = a
    rw [ht_le 0 n₁.zero_le]
    exact h10
  · change t ⟨n₁ + n₂, _⟩ = c
    rw [ht_ge (n₁ + n₂) (Nat.le_add_right n₁ n₂) (Nat.lt_succ_self _)]
    convert h2n using 2; exact Fin.ext (by simp)
  · intro j k hjk
    have hjk' : j.1 ≤ k.1 := Fin.mk_le_mk.mp hjk
    by_cases hj : j.1 ≤ n₁ <;> by_cases hk : k.1 ≤ n₁
    · rw [show j = ⟨j.1, j.2⟩ from rfl, show k = ⟨k.1, k.2⟩ from rfl, ht_le j.1 hj, ht_le k.1 hk]
      exact h1m (Fin.mk_le_mk.mpr hjk')
    · rw [show j = ⟨j.1, j.2⟩ from rfl, show k = ⟨k.1, k.2⟩ from rfl,
        ht_le j.1 hj, ht_ge k.1 (by omega) k.2]
      exact (h1m (Fin.mk_le_mk.mpr hj)).trans (le_of_eq_of_le hn1 (h2m (Fin.zero_le _)))
    · exfalso; exact hj (hjk'.trans hk)
    · rw [show j = ⟨j.1, j.2⟩ from rfl, show k = ⟨k.1, k.2⟩ from rfl,
        ht_ge j.1 (by omega) j.2, ht_ge k.1 (by omega) k.2]
      exact h2m (Fin.mk_le_mk.mpr (by omega))
  · by_cases hi : i.1 < n₁
    · have hs_eq : s i = s₁ ⟨i.1, hi⟩ := by simp [s, hi]
      have htcs : t i.castSucc = t₁ ⟨i.1, by omega⟩ := ht_le i.1 (Nat.le_of_lt hi)
      have htsu : t i.succ = t₁ ⟨i.1 + 1, by omega⟩ := ht_le (i.1 + 1) hi
      rw [hs_eq, htcs, htsu]
      exact h1s ⟨i.1, hi⟩
    · have hs_eq : s i = s₂ ⟨i.1 - n₁, by omega⟩ := by simp [s, hi]
      have htcs : t i.castSucc = t₂ ⟨i.1 - n₁, by omega⟩ :=
        ht_ge i.1 (by omega) i.castSucc.2
      have htsu : t i.succ = t₂ ⟨i.1 + 1 - n₁, by omega⟩ :=
        ht_ge (i.1 + 1) (by omega) i.succ.2
      rw [hs_eq, htcs, htsu]
      have hsub : (⟨i.1 + 1 - n₁, by omega⟩ : Fin (n₂ + 1)) =
          (⟨i.1 - n₁, by omega⟩ : Fin n₂).succ := Fin.ext (by dsimp; omega)
      rw [hsub]
      exact h2s ⟨i.1 - n₁, by omega⟩

end TaggedSegment

section Helpers
variable {X : Type*} [TopologicalSpace X]

private lemma exists_tagged_partition_of_open {α : I → X} (hα : Continuous α)
    {O : I → Set X} (hO : ∀ t, IsOpen (O t) ∧ α t ∈ O t) :
    ∃ (n : ℕ) (part : unitInterval.Partition n) (s : Fin n → I),
      ∀ i : Fin n, (s i = part.t i.castSucc ∨ s i = part.t i.succ) ∧
        MapsTo α (Icc (part.t i.castSucc) (part.t i.succ)) (O (s i)) := by
  have hδ : ∀ t : I, ∃ d : ℝ, 0 < d ∧
      ∀ u : I, |(u : ℝ) - t| ≤ d → α u ∈ O t := fun t ↦ by
    obtain ⟨d, hd, hball⟩ := Metric.mem_nhds_iff.mp
      (((hO t).1.preimage hα).mem_nhds (hO t).2)
    refine ⟨d / 2, half_pos hd, fun u hu ↦ hball ?_⟩
    rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq]
    linarith
  choose δ hδ_pos hδ_sub using hδ
  let S : Set ℝ := {r : ℝ | ∃ b : I, (b : ℝ) = r ∧ TaggedSegBound α O δ 0 b}
  have hS0 : (0 : ℝ) ∈ S := ⟨0, rfl, 0, fun _ ↦ 0, fun i ↦ Fin.elim0 i, rfl, rfl,
    fun _ _ _ ↦ le_rfl, fun i ↦ Fin.elim0 i⟩
  have hSbdd : BddAbove S := ⟨1, by rintro _ ⟨b, hb, _⟩; exact hb ▸ b.2.2⟩
  let r₀ : ℝ := sSup S
  have hr₀_0 : 0 ≤ r₀ := le_csSup hSbdd hS0
  have hr₀_1 : r₀ ≤ 1 := csSup_le ⟨0, hS0⟩ fun _ ⟨b, hb, _⟩ ↦ hb ▸ b.2.2
  let b₀ : I := ⟨r₀, hr₀_0, hr₀_1⟩
  have hb₀ : TaggedSegBound α O δ 0 b₀ := by
    obtain ⟨a, haS, ha_lt⟩ : ∃ a ∈ S, r₀ - δ b₀ / 2 < a := by
      rcases eq_or_lt_of_le hr₀_0 with hr0 | hr0
      · exact ⟨0, hS0, by simp only [← hr0]; linarith [hδ_pos b₀]⟩
      · exact exists_lt_of_lt_csSup ⟨0, hS0⟩ (by linarith [hδ_pos b₀])
    obtain ⟨aI, rfl, ha_seg⟩ := haS
    have ha_le : aI ≤ b₀ := le_csSup hSbdd ⟨aI, rfl, ha_seg⟩
    refine taggedSegBound_trans ha_seg ⟨1, ![aI, b₀], ![b₀], rfl, rfl,
      fun j k hjk ↦ ?_, fun i ↦ ?_⟩
    · fin_cases j <;> fin_cases k <;>
        first | exact le_rfl | exact ha_le | exact absurd hjk (by decide)
    · fin_cases i
      refine ⟨Or.inr rfl, ?_, fun u hu ↦ hδ_sub b₀ u ?_⟩
      · change r₀ - aI ≤ δ b₀; linarith [hδ_pos b₀]
      · rw [abs_le]
        have hu1 : (aI : ℝ) ≤ u := hu.1
        have hu2 : (u : ℝ) ≤ r₀ := hu.2
        constructor <;> linarith
  have hb₀_1 : b₀ = 1 := by
    by_contra hne
    have hlt1 : r₀ < 1 := lt_of_le_of_ne hr₀_1 (by simpa [b₀] using Subtype.coe_ne_coe.mpr hne)
    let c : ℝ := min 1 (r₀ + δ b₀ / 2)
    have hc0 : 0 ≤ c := le_min zero_le_one (by linarith [hr₀_0, hδ_pos b₀])
    have hc1 : c ≤ 1 := min_le_left _ _
    let cI : I := ⟨c, hc0, hc1⟩
    have hbc : b₀ ≤ cI := le_min hr₀_1 (by linarith [hδ_pos b₀])
    have hc_lt : r₀ < c := lt_min hlt1 (by linarith [hδ_pos b₀])
    have hc_bnd : TaggedSegBound α O δ b₀ cI := ⟨1, ![b₀, cI], ![b₀], rfl, rfl,
      fun j k hjk ↦ by
        fin_cases j <;> fin_cases k <;>
          first | exact le_rfl | exact hbc | exact absurd hjk (by decide),
      fun i ↦ by
        fin_cases i
        refine ⟨Or.inl rfl, ?_, fun u hu ↦ hδ_sub b₀ u ?_⟩
        · change c - r₀ ≤ δ b₀
          have : c ≤ r₀ + δ b₀ / 2 := min_le_right _ _
          linarith [hδ_pos b₀]
        · rw [abs_le]
          have hu1 : r₀ ≤ u := hu.1
          have hu2 : (u : ℝ) ≤ c := hu.2
          have hc2 : c ≤ r₀ + δ b₀ / 2 := min_le_right _ _
          constructor <;> linarith [hδ_pos b₀]⟩
    exact not_le.mpr hc_lt (le_csSup hSbdd ⟨cI, rfl, taggedSegBound_trans hb₀ hc_bnd⟩)
  obtain ⟨n, t, s, ht0, htn, ht_mono, hs⟩ := hb₀
  rw [hb₀_1] at htn
  have hn_pos : 0 < n := by
    by_contra h0
    have hn0 : n = 0 := by omega
    subst hn0
    have h01 : (0 : I) = 1 := ht0.symm.trans (by simpa [Fin.last] using htn)
    exact zero_ne_one h01
  exact ⟨n, ⟨t, ht_mono, ht0, htn⟩, s, fun i ↦ ⟨(hs i).1, (hs i).2.2⟩⟩

/-- In a locally path-connected space, given open neighborhoods `O t ∋ α t` along `α : Path a b`,
there exists a tagged partition `part` with `0 < n`, tags
`s i ∈ {part.t i.castSucc, part.t i.succ}`, and open path-connected vertex neighborhoods `V j`
covering `α (part.t j)` such that `V i.castSucc` and `V i.succ` both lie in `O (s i)`. -/
theorem exists_tagged_tube [LocallyPathConnectedSpace X] {a b : X} (α : Path a b)
    {O : I → Set X} (hO : ∀ t, IsOpen (O t) ∧ α t ∈ O t) :
    ∃ (n : ℕ) (part : unitInterval.Partition n) (s : Fin n → I) (V : Fin (n + 1) → Set X),
      0 < n ∧
      (∀ j, IsOpen (V j) ∧ IsPathConnected (V j) ∧ α (part.t j) ∈ V j) ∧
      (∀ i : Fin n, (s i = part.t i.castSucc ∨ s i = part.t i.succ) ∧
        MapsTo α (Icc (part.t i.castSucc) (part.t i.succ)) (O (s i)) ∧
        V i.castSucc ⊆ O (s i) ∧ V i.succ ⊆ O (s i)) := by
  obtain ⟨n, part, s, hs⟩ := exists_tagged_partition_of_open α.continuous hO
  have hn_pos : 0 < n := by
    by_contra h0
    have hn0 : n = 0 := by omega
    subst hn0
    have h01 : (0 : I) = 1 := part.t_zero.symm.trans (by simpa [Fin.last] using part.t_last)
    exact zero_ne_one h01
  obtain ⟨V, hV_open, hV_pc, hαV, hV_cs, hV_su⟩ := unitInterval.exists_vertex_family part.mono
    (fun i ↦ (hO (s i)).1) (fun i ↦ (hs i).2)
  exact ⟨n, part, s, V, hn_pos, fun j ↦ ⟨hV_open j, hV_pc j, hαV j⟩,
    fun i ↦ ⟨(hs i).1, (hs i).2, hV_cs i, hV_su i⟩⟩

private lemma loopOfPair_trans_left {x₀ x y : X} (α : Path x₀ x) (β₁ β₂ : Path x y) :
    loopOfPair (α.trans β₁) (α.trans β₂) =
      loopToFundamentalGroup ((α.trans (β₁.trans β₂.symm)).trans α.symm) := by
  rw [loopOfPair_def, ← loopToFundamentalGroup_def]
  refine loopToFundamentalGroup_eq_of_homotopic ?_; rw [Path.trans_symm]
  exact ((Path.Homotopic.trans_assoc α β₁ (β₂.symm.trans α.symm)).trans
    ((Path.Homotopic.refl α).hcomp (Path.Homotopic.trans_assoc β₁ β₂.symm α.symm).symm)).trans
    (Path.Homotopic.trans_assoc α (β₁.trans β₂.symm) α.symm).symm

end Helpers

/-! ### Shared tube-transfer helper and Theorem 3.1 -/

section Theorem31
variable {X : Type*} [TopologicalSpace X]

private lemma mkWhisker_ofPath {x₀ x : X} (H : Subgroup (FundamentalGroup X x₀))
    (α : Path x₀ x) : mkWhisker H (BasedPath.ofPath α) = mkWhiskerPath H α :=
  congrArg toWhisker (mkH_ofPath H α)

private lemma mkWhisker_eq_mkWhiskerPath {x₀ : X} (H : Subgroup (FundamentalGroup X x₀))
    (β : BasedPath x₀) : mkWhisker H β = mkWhiskerPath H β.toPath := by
  rw [← mkWhisker_ofPath H β.toPath, BasedPath.ofPath_toPath_self]

private lemma exists_open_nhds_basedPath_transfer
    [LocallyPathConnectedSpace X] {x₀ y : X} {H : Subgroup (FundamentalGroup X x₀)} [H.Normal]
    (α : Path x₀ y) {U : Set X} (hU : IsOpen U) (hyU : y ∈ U)
    (P : Path y y → Prop)
    (hP_refl : P (Path.refl y))
    (hP_trans : ∀ ⦃η₁ η₂ : Path y y⦄, P η₁ → P η₂ → P (η₁.trans η₂))
    (hO : ∀ t : I, ∃ O : Set X, IsOpen O ∧ α t ∈ O ∧
      ∀ η : Path (α t) (α t), range η ⊆ O →
        ∃ δ : Path y y, P δ ∧
          mkWhiskerPath H
            (α.trans (((((α.subpath t 1).cast rfl α.target.symm).symm).trans η).trans
              ((α.subpath t 1).cast rfl α.target.symm))) =
            mkWhiskerPath H (α.trans δ)) :
    ∃ W : Set (BasedPath x₀), IsOpen W ∧ BasedPath.ofPath α ∈ W ∧
      ∀ β ∈ W, ∃ (Δ : Path y y) (τ : Path y (BasedPath.endpoint β)),
        P Δ ∧ range τ ⊆ U ∧
          mkWhiskerPath H β.toPath = mkWhiskerPath H ((α.trans Δ).trans τ) := by
  let α_sub : ∀ t : I, Path (α t) y := fun t ↦ (α.subpath t 1).cast rfl α.target.symm
  choose O hO_open hαO hO_tr using hO
  obtain ⟨n, part, s, V_raw, _, hV_raw, hpart_raw⟩ :=
    exists_tagged_tube α fun t ↦ ⟨hO_open t, hαO t⟩
  let V : Fin (n + 1) → Set X := fun j ↦
    if hj : j = Fin.last n then pathComponentIn (V_raw j ∩ U) (α (part.t j)) else V_raw j
  have hV : ∀ j, IsOpen (V j) ∧ IsPathConnected (V j) ∧ α (part.t j) ∈ V j := fun j ↦ by
    dsimp [V]; split_ifs with hj
    · have hmem : α (part.t j) ∈ V_raw j ∩ U := ⟨(hV_raw j).2.2, by
        rw [hj, part.t_last, α.target]; exact hyU⟩
      exact ⟨((hV_raw j).1.inter hU).pathComponentIn _, isPathConnected_pathComponentIn hmem,
        mem_pathComponentIn_self hmem⟩
    · exact hV_raw j
  have hV_sub : ∀ j, V j ⊆ V_raw j := fun j ↦ by
    dsimp [V]; split_ifs with hj
    · exact pathComponentIn_subset.trans inter_subset_left
    · exact Subset.rfl
  have hV_last_U : V (Fin.last n) ⊆ U := by
    dsimp [V]
    split_ifs with h
    · exact pathComponentIn_subset.trans inter_subset_right
    · exact absurd rfl h
  have hpart : ∀ i : Fin n, (s i = part.t i.castSucc ∨ s i = part.t i.succ) ∧
      MapsTo α (Icc (part.t i.castSucc) (part.t i.succ)) (O (s i)) ∧
      V i.castSucc ⊆ O (s i) ∧ V i.succ ⊆ O (s i) := fun i ↦
    ⟨(hpart_raw i).1, (hpart_raw i).2.1, (hV_sub _).trans (hpart_raw i).2.2.1,
      (hV_sub _).trans (hpart_raw i).2.2.2⟩
  let W_map : Set C(I, X) :=
    {f : C(I, X) | (∀ i : Fin n, MapsTo f (Icc (part.t i.castSucc) (part.t i.succ)) (O (s i))) ∧
      ∀ j : Fin (n + 1), f (part.t j) ∈ V j}
  have hW_map_open : IsOpen W_map :=
    part.isOpen_setOf_mapsTo_Icc_and_mem (fun i ↦ hO_open (s i)) (fun j ↦ (hV j).1)
  let W : Set (BasedPath x₀) := Subtype.val ⁻¹' W_map
  have hW_open : IsOpen W := hW_map_open.preimage continuous_subtype_val
  have hαW : BasedPath.ofPath α ∈ W := ⟨fun i ↦ (hpart i).2.1, fun j ↦ (hV j).2.2⟩
  refine ⟨W, hW_open, hαW, fun β ⟨hβO, hβV⟩ ↦ ?_⟩
  let βp : Path x₀ (BasedPath.endpoint β) := β.toPath
  have hβ_conn : ∀ j : Fin (n + 1), JoinedIn (V j) (α (part.t j)) (βp (part.t j)) := fun j ↦
    (hV j).2.1.joinedIn _ (hV j).2.2 _ (hβV j)
  let γ : ∀ j : Fin (n + 1), Path (α (part.t j)) (βp (part.t j)) := fun j ↦
    if hj0 : j = 0 then (Path.refl x₀).cast (by simp [hj0]) (by simp [hj0])
    else (hβ_conn j).somePath
  have hγV : ∀ j : Fin (n + 1), range (γ j) ⊆ V j := fun j ↦ by
    dsimp [γ]; split_ifs with hj0
    · subst hj0; rintro _ ⟨_, rfl⟩; simpa using (hV 0).2.2
    · exact range_subset_iff.mpr (hβ_conn j).somePath_mem
  let η : ∀ i : Fin n, Path (α (part.t i.castSucc)) (α (part.t i.castSucc)) := fun i ↦
    (((γ i.castSucc).trans (βp.subpath (part.t i.castSucc) (part.t i.succ))).trans
      (γ i.succ).symm).trans
      (α.subpath (part.t i.castSucc) (part.t i.succ)).symm
  have hη_sub : ∀ i : Fin n, range (η i) ⊆ O (s i) := fun i ↦ by
    dsimp [η]; rw [Path.trans_range, Path.trans_range, Path.trans_range]
    refine union_subset (union_subset (union_subset ?_ ?_) ?_) ?_
    · rintro _ ⟨t, rfl⟩; exact (hpart i).2.2.1 (hγV i.castSucc (mem_range_self _))
    · rintro _ ⟨t, rfl⟩
      exact hβO i ⟨Icc.le_convexComb (part.t_castSucc_le_succ i) t,
        Icc.convexComb_le (part.t_castSucc_le_succ i) t⟩
    · rintro _ ⟨t, rfl⟩; exact (hpart i).2.2.2 (hγV i.succ (mem_range_self _))
    · rintro _ ⟨t, rfl⟩
      exact (hpart i).2.1 ⟨Icc.le_convexComb (part.t_castSucc_le_succ i) (σ t),
        Icc.convexComb_le (part.t_castSucc_le_succ i) (σ t)⟩
  have hseg_loop : ∀ i : Fin n,
      ∃ δ : Path y y, P δ ∧
        mkWhiskerPath H (α.trans (((α_sub (part.t i.castSucc)).symm.trans (η i)).trans
          (α_sub (part.t i.castSucc)))) = mkWhiskerPath H (α.trans δ) := fun i ↦ by
    rcases (hpart i).1 with hsi | hsi
    · exact hO_tr (part.t i.castSucc) (η i) ((hη_sub i).trans (congrArg O hsi).subset)
    · let seg_α := α.subpath (part.t i.castSucc) (part.t i.succ)
      let seg_β := βp.subpath (part.t i.castSucc) (part.t i.succ)
      let η' : Path (α (part.t i.succ)) (α (part.t i.succ)) :=
        ((seg_α.symm.trans (γ i.castSucc)).trans seg_β).trans (γ i.succ).symm
      have hη'_sub : range η' ⊆ O (part.t i.succ) := by
        refine Subset.trans ?_ (congrArg O hsi).subset
        dsimp [η']; rw [Path.trans_range, Path.trans_range, Path.trans_range]
        refine union_subset (union_subset (union_subset ?_ ?_) ?_) ?_
        · rintro _ ⟨t, rfl⟩
          exact (hpart i).2.1 ⟨Icc.le_convexComb (part.t_castSucc_le_succ i) (σ t),
            Icc.convexComb_le (part.t_castSucc_le_succ i) (σ t)⟩
        · rintro _ ⟨t, rfl⟩; exact (hpart i).2.2.1 (hγV i.castSucc (mem_range_self _))
        · rintro _ ⟨t, rfl⟩
          exact hβO i ⟨Icc.le_convexComb (part.t_castSucc_le_succ i) t,
            Icc.convexComb_le (part.t_castSucc_le_succ i) t⟩
        · rintro _ ⟨t, rfl⟩; exact (hpart i).2.2.2 (hγV i.succ (mem_range_self _))
      obtain ⟨δ, hδP, hδ_eq⟩ := hO_tr (part.t i.succ) η' hη'_sub
      refine ⟨δ, hδP, (mkWhiskerPath_eq_of_homotopic H ?_).trans hδ_eq⟩
      apply Path.Homotopic.Quotient.exact
      have hα_split' : Path.Homotopic.Quotient.mk (α_sub (part.t i.castSucc)) =
          (Path.Homotopic.Quotient.mk seg_α).trans
            (Path.Homotopic.Quotient.mk (α_sub (part.t i.succ))) :=
        (Path.Homotopic.Quotient.subpath_cast_trans α (part.t i.castSucc) (part.t i.succ) 1
          rfl rfl α.target.symm).symm
      have hα_split : (Path.Homotopic.Quotient.mk (α_sub (part.t i.castSucc))).symm =
          (Path.Homotopic.Quotient.mk (α_sub (part.t i.succ))).symm.trans
            (Path.Homotopic.Quotient.mk seg_α).symm := by
        rw [hα_split', ← Path.Homotopic.Quotient.mk_symm, ← Path.Homotopic.Quotient.mk_symm]
        change (Path.Homotopic.Quotient.mk (seg_α.trans (α_sub (part.t i.succ)))).symm = _
        rw [← Path.Homotopic.Quotient.mk_symm, Path.trans_symm, Path.Homotopic.Quotient.mk_trans]
      change Path.Homotopic.Quotient.mk
          (α.trans (((α_sub (part.t i.castSucc)).symm.trans (η i)).trans
            (α_sub (part.t i.castSucc)))) =
        Path.Homotopic.Quotient.mk
          (α.trans (((α_sub (part.t i.succ)).symm.trans η').trans (α_sub (part.t i.succ))))
      dsimp only [η, η', seg_α, seg_β] at hα_split hα_split' ⊢
      simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm]
      rw [hα_split, hα_split']
      simp only [Path.Homotopic.Quotient.trans_assoc]
      rw [← Path.Homotopic.Quotient.trans_assoc
          (Path.Homotopic.Quotient.mk (α.subpath (part.t i.castSucc) (part.t i.succ))).symm
          (Path.Homotopic.Quotient.mk (α.subpath (part.t i.castSucc) (part.t i.succ))),
        Path.Homotopic.Quotient.symm_trans, Path.Homotopic.Quotient.refl_trans]
  choose δ hδP hδ_eq using hseg_loop
  let Δ_fwd : Fin (n + 1) → Path y y := fun j ↦
    Fin.induction (Path.refl y) (fun i acc ↦ acc.trans (δ i)) j
  have hΔ_fwd : ∀ j : Fin (n + 1), P (Δ_fwd j) := fun j ↦ by
    induction j using Fin.induction with
    | zero => exact hP_refl
    | succ i ih => exact hP_trans ih (hδP i)
  let B : Fin (n + 1) → Path x₀ y := fun j ↦
    (((βp.subpath 0 (part.t j)).cast βp.source.symm rfl).trans (γ j).symm).trans
      (α_sub (part.t j))
  have hB0 : mkWhiskerPath H (B 0) = mkWhiskerPath H α := by
    refine mkWhiskerPath_eq_of_homotopic H ?_
    have ha0 : x₀ = α (part.t 0) := by simp [part.t_zero]
    have hb0 : x₀ = βp (part.t 0) := by simp [part.t_zero]
    have hsub0 : (βp.subpath 0 (part.t 0)).cast βp.source.symm rfl =
        (Path.refl x₀).cast rfl hb0.symm := by
      ext s; simp [Path.coe_subpath, part.t_zero]
    have hγ0 : γ 0 = (Path.refl x₀).cast ha0.symm hb0.symm := by ext s; simp [γ]
    have hα0 : α_sub (part.t 0) = α.cast ha0.symm rfl := by
      ext s; simp [α_sub, Path.coe_subpath, part.t_zero]
    have h_aux : ∀ {a b : X} (ha : x₀ = a) (hb : x₀ = b)
        (p₁ : Path x₀ b) (p₂ : Path a b) (p₃ : Path a y),
        p₁ = (Path.refl x₀).cast rfl hb.symm → p₂ = (Path.refl x₀).cast ha.symm hb.symm →
        p₃ = α.cast ha.symm rfl → ((p₁.trans p₂.symm).trans p₃).Homotopic α := by
      rintro a b rfl rfl p₁ p₂ p₃ rfl rfl rfl
      apply Path.Homotopic.Quotient.exact; simp
    exact h_aux ha0 hb0 _ _ _ hsub0 hγ0 hα0
  have hB_step : ∀ i : Fin n,
      mkWhiskerPath H (B i.succ) =
        mkWhiskerPath H ((B i.castSucc).trans
          (((α_sub (part.t i.castSucc)).symm.trans (η i)).trans (α_sub (part.t i.castSucc)))) := by
    intro i
    refine mkWhiskerPath_eq_of_homotopic H ?_
    apply Path.Homotopic.Quotient.exact
    have hβ_split : Path.Homotopic.Quotient.mk
        ((βp.subpath 0 (part.t i.succ)).cast βp.source.symm rfl) =
        (Path.Homotopic.Quotient.mk
          ((βp.subpath 0 (part.t i.castSucc)).cast βp.source.symm rfl)).trans
          (Path.Homotopic.Quotient.mk
            (βp.subpath (part.t i.castSucc) (part.t i.succ))) :=
      (Path.Homotopic.Quotient.subpath_cast_trans βp 0 (part.t i.castSucc) (part.t i.succ)
        βp.source.symm rfl rfl).symm
    have hα_split : Path.Homotopic.Quotient.mk (α_sub (part.t i.castSucc)) =
        (Path.Homotopic.Quotient.mk (α.subpath (part.t i.castSucc) (part.t i.succ))).trans
          (Path.Homotopic.Quotient.mk (α_sub (part.t i.succ))) :=
      (Path.Homotopic.Quotient.subpath_cast_trans α (part.t i.castSucc) (part.t i.succ) 1
        rfl rfl α.target.symm).symm
    have hα_symm_split : (Path.Homotopic.Quotient.mk (α_sub (part.t i.castSucc))).symm =
        (Path.Homotopic.Quotient.mk (α_sub (part.t i.succ))).symm.trans
          (Path.Homotopic.Quotient.mk (α.subpath (part.t i.castSucc) (part.t i.succ))).symm := by
      rw [hα_split, ← Path.Homotopic.Quotient.mk_symm, ← Path.Homotopic.Quotient.mk_symm]
      change (Path.Homotopic.Quotient.mk ((α.subpath _ _).trans (α_sub (part.t i.succ)))).symm = _
      rw [← Path.Homotopic.Quotient.mk_symm, Path.trans_symm, Path.Homotopic.Quotient.mk_trans]
    dsimp only [B, η]
    simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm]
    rw [hβ_split, hα_symm_split, hα_split]
    simp only [Path.Homotopic.Quotient.trans_assoc]
    rw [← Path.Homotopic.Quotient.trans_assoc (Path.Homotopic.Quotient.mk (α_sub (part.t i.succ))),
      Path.Homotopic.Quotient.trans_symm, Path.Homotopic.Quotient.refl_trans,
      ← Path.Homotopic.Quotient.trans_assoc
        (Path.Homotopic.Quotient.mk (α.subpath (part.t i.castSucc) (part.t i.succ))),
      Path.Homotopic.Quotient.trans_symm, Path.Homotopic.Quotient.refl_trans,
      ← Path.Homotopic.Quotient.trans_assoc (Path.Homotopic.Quotient.mk (γ i.castSucc)).symm,
      Path.Homotopic.Quotient.symm_trans, Path.Homotopic.Quotient.refl_trans,
      ← Path.Homotopic.Quotient.trans_assoc
        (Path.Homotopic.Quotient.mk (α.subpath (part.t i.castSucc) (part.t i.succ))).symm,
      Path.Homotopic.Quotient.symm_trans, Path.Homotopic.Quotient.refl_trans]
  have hB_chain : ∀ j : Fin (n + 1),
      mkWhiskerPath H (B j) = mkWhiskerPath H (α.trans (Δ_fwd j)) := by
    intro j
    induction j using Fin.induction with
    | zero =>
      exact hB0.trans (mkWhiskerPath_eq_of_homotopic H (Path.Homotopic.trans_refl α).symm)
    | succ i ih =>
      have hconj : mkWhiskerPath H ((B i.castSucc).trans
          (((α_sub (part.t i.castSucc)).symm.trans (η i)).trans (α_sub (part.t i.castSucc)))) =
          mkWhiskerPath H ((α.trans (Δ_fwd i.castSucc)).trans (δ i)) := by
        rw [mkWhiskerPath_eq_iff]
        let b := B i.castSucc
        let a := α.trans (Δ_fwd i.castSucc)
        let d_path : Path x₀ x₀ := a.trans α.symm
        let ω₁ := ((α_sub (part.t i.castSucc)).symm.trans (η i)).trans (α_sub (part.t i.castSucc))
        let ω₂ := δ i
        have hg : loopOfPair b a ∈ H := mkWhiskerPath_eq_iff.mp ih
        have hk : loopOfPair (α.trans ω₁) (α.trans ω₂) ∈ H := mkWhiskerPath_eq_iff.mp (hδ_eq i)
        have hhom_pair : ((b.trans ω₁).trans (a.trans ω₂).symm).Homotopic
            ((((b.trans a.symm).trans d_path).trans
              ((α.trans ω₁).trans (α.trans ω₂).symm)).trans d_path.symm) := by
          apply Path.Homotopic.Quotient.exact
          dsimp [d_path]
          simp only [quotient_trans_symm, Path.Homotopic.Quotient.symm_symm,
            Path.Homotopic.Quotient.trans_assoc]
          rw [← Path.Homotopic.Quotient.trans_assoc (Path.Homotopic.Quotient.mk α).symm,
            Path.Homotopic.Quotient.symm_trans, Path.Homotopic.Quotient.refl_trans,
            ← Path.Homotopic.Quotient.trans_assoc (Path.Homotopic.Quotient.mk α).symm,
            Path.Homotopic.Quotient.symm_trans, Path.Homotopic.Quotient.refl_trans,
            ← Path.Homotopic.Quotient.trans_assoc (Path.Homotopic.Quotient.mk a).symm,
            Path.Homotopic.Quotient.symm_trans, Path.Homotopic.Quotient.refl_trans]
        have hloop_eq : loopOfPair (b.trans ω₁) (a.trans ω₂) =
            ((loopToFundamentalGroup d_path)⁻¹ *
              loopOfPair (α.trans ω₁) (α.trans ω₂) *
              loopToFundamentalGroup d_path) * loopOfPair b a := by
          rw [loopOfPair_def, ← loopToFundamentalGroup_def,
            loopToFundamentalGroup_eq_of_homotopic hhom_pair,
            loopToFundamentalGroup_trans, loopToFundamentalGroup_trans,
            loopToFundamentalGroup_trans, loopToFundamentalGroup_symm]
          simp only [loopOfPair_def, ← loopToFundamentalGroup_def, mul_assoc]
        rw [hloop_eq]
        exact H.mul_mem
          (by simpa using ‹H.Normal›.conj_mem _ hk (loopToFundamentalGroup d_path)⁻¹) hg
      exact (hB_step i).trans (hconj.trans
        (mkWhiskerPath_eq_of_homotopic H (Path.Homotopic.trans_assoc α (Δ_fwd i.castSucc) (δ i))))
  let hγ_last : Path y (BasedPath.endpoint β) :=
    (γ (Fin.last n)).cast (by rw [part.t_last, α.target]) (by rw [part.t_last, βp.target])
  have hB_last : mkWhiskerPath H (B (Fin.last n)) = mkWhiskerPath H (βp.trans hγ_last.symm) := by
    refine mkWhiskerPath_eq_of_homotopic H ?_
    have hal : y = α (part.t (Fin.last n)) := (by rw [part.t_last, α.target])
    have hbl : BasedPath.endpoint β = βp (part.t (Fin.last n)) := (by rw [part.t_last, βp.target])
    have hsubl : (βp.subpath 0 (part.t (Fin.last n))).cast βp.source.symm rfl =
        βp.cast rfl hbl.symm := by
      ext s; simp [Path.coe_subpath, part.t_last]
    have hγl : γ (Fin.last n) =
        (hγ_last.cast hal.symm hbl.symm :
          Path (α (part.t (Fin.last n))) (βp (part.t (Fin.last n)))) := by
      ext s; rfl
    have hαl : α_sub (part.t (Fin.last n)) = (Path.refl y).cast hal.symm rfl := by
      ext s; simp [α_sub, Path.coe_subpath, part.t_last]
    have h_aux : ∀ {a b : X} (ha : y = a) (hb : BasedPath.endpoint β = b)
        (p₁ : Path x₀ b) (p₂ : Path a b) (p₃ : Path a y),
        p₁ = βp.cast rfl hb.symm → p₂ = hγ_last.cast ha.symm hb.symm →
        p₃ = (Path.refl y).cast ha.symm rfl →
        ((p₁.trans p₂.symm).trans p₃).Homotopic (βp.trans hγ_last.symm) := by
      rintro a b rfl rfl p₁ p₂ p₃ rfl rfl rfl
      apply Path.Homotopic.Quotient.exact; simp
    exact h_aux hal hbl _ _ _ hsubl hγl hαl
  have hlast_tr := mkWhiskerPath_trans_congr (hB_last.symm.trans (hB_chain (Fin.last n))) hγ_last
  have hβ_eq : mkWhiskerPath H βp =
      mkWhiskerPath H ((α.trans (Δ_fwd (Fin.last n))).trans hγ_last) := by
    refine (mkWhiskerPath_eq_of_homotopic H ?_).trans hlast_tr
    apply Path.Homotopic.Quotient.exact
    simp [Path.Homotopic.Quotient.trans_assoc]
  exact ⟨Δ_fwd (Fin.last n), hγ_last, hΔ_fwd (Fin.last n),
    fun _ ⟨t, ht⟩ ↦ ht ▸ hV_last_U (hγV (Fin.last n) (mem_range_self t)), hβ_eq⟩

private lemma path_mem_preimage_whiskerSet_of_isHSLTSpace
    [LocallyPathConnectedSpace X] {x₀ : X} {H : Subgroup (FundamentalGroup X x₀)}
    [H.Normal] (hH : IsHSLTSpace x₀ H) {x : X} (α : Path x₀ x) {U : Set X}
    (hU : IsOpen U) (hxU : x ∈ U) :
    ∃ W : Set (BasedPath x₀), IsOpen W ∧ BasedPath.ofPath α ∈ W ∧
      ∀ β ∈ W, mkWhisker H β ∈ whiskerSetWh H α U := by
  let K : Subgroup (FundamentalGroup X x) := conjSubgroup H α
  have hK_slt : IsHSLTAt x K := (isHSLTSpace_def H).mp hH x α
  let α_sub : ∀ t : I, Path (α t) x := fun t ↦ (α.subpath t 1).cast rfl α.target.symm
  have hO : ∀ t : I, ∃ O : Set X, IsOpen O ∧ α t ∈ O ∧
      ∀ η : Path (α t) (α t), range η ⊆ O →
        ∃ δ : Path x x, range δ ⊆ U ∧
          mkWhiskerPath H (α.trans (((α_sub t).symm.trans η).trans (α_sub t))) =
            mkWhiskerPath H (α.trans δ) := fun t ↦ by
    have hspec := (isHSLTAt_def K).mp hK_slt (α_sub t).symm hU hxU
    simp only [Path.symm_symm] at hspec
    obtain ⟨O, hO_open, hαO, htr⟩ := hspec
    refine ⟨O, hO_open, hαO, fun η hηO ↦ ?_⟩
    obtain ⟨δ, hδU, hδ_eq⟩ := htr η hηO
    refine ⟨δ, hδU, ?_⟩
    rw [mkWhiskerPath_eq_iff, loopOfPair_trans_left]
    rw [mkWhiskerPath_eq_iff, loopOfPair_def, ← loopToFundamentalGroup_def,
      loopToFundamentalGroup_mem_conjSubgroup_iff] at hδ_eq
    exact hδ_eq
  obtain ⟨W, hW_open, hαW, hW_tr⟩ :=
    exists_open_nhds_basedPath_transfer α hU hxU (fun δ ↦ range δ ⊆ U)
      (by rintro _ ⟨_, rfl⟩; exact hxU) (fun η₁ η₂ h₁ h₂ ↦ by
        rw [Path.trans_range]; exact union_subset h₁ h₂) hO
  refine ⟨W, hW_open, hαW, fun β hβW ↦ ?_⟩
  obtain ⟨Δ, τ, hΔU, hτU, hβ_eq⟩ := hW_tr β hβW
  rw [mkWhisker_eq_mkWhiskerPath, hβ_eq, mem_whiskerSetWh_iff]
  refine ⟨BasedPath.endpoint β, Δ.trans τ, ?_,
    mkWhiskerPath_eq_of_homotopic H (Path.Homotopic.trans_assoc α Δ τ)⟩
  rw [Path.trans_range]; exact union_subset hΔU hτU

/-- For a locally path-connected space `X` and a normal subgroup `H ≤ FundamentalGroup X x₀`,
`X` is an `H`-SLT space if and only if the whisker topology and the compact-open quotient topology
coincide on `EndpointQuotient x₀ H`. -/
theorem isHSLTSpace_iff_whiskerTopology_eq_topTopology [LocallyPathConnectedSpace X]
    {x₀ : X} {H : Subgroup (FundamentalGroup X x₀)} [H.Normal] :
    IsHSLTSpace x₀ H ↔ whiskerTopology x₀ H = topTopology x₀ H := by
  refine ⟨fun hH ↦ ?_, fun htop ↦ ?_⟩
  · refine le_antisymm (whiskerTopology_le_topTopology x₀ H) ?_
    intro S hS
    rw [isOpen_topTopology_iff, isOpen_iff_mem_nhds]
    intro β hβS
    have hS_wh : IsOpen (ofWhisker (x₀ := x₀) (H := H) ⁻¹' S) :=
      isOpen_whiskerTopology_iff.mp hS
    obtain ⟨x, α, hα_eq⟩ := exists_mkWhiskerPath_eq H (mkWhisker H β)
    have hα_in : toWhisker (mkH H β) ∈ ofWhisker (x₀ := x₀) (H := H) ⁻¹' S := by
      change mkH H β ∈ S; exact hβS
    have hmk_eq : mkWhisker H β = toWhisker (mkH H β) := by rfl
    rw [← hmk_eq, hα_eq] at hα_in
    obtain ⟨U, ⟨hU, hxU⟩, hU_sub⟩ :=
      (hasBasis_nhds_mkWhiskerPath_open H α).mem_iff.mp (hS_wh.mem_nhds hα_in)
    have hpre_sub : (mkH H ⁻¹' (toWhisker ⁻¹' whiskerSetWh H α U)) ⊆ (mkH H ⁻¹' S) :=
      fun _ hγ ↦ hU_sub hγ
    have hα_eq_to : mkWhiskerPath H β.toPath = mkWhiskerPath H α :=
      (mkWhisker_eq_mkWhiskerPath H β).symm.trans hα_eq
    obtain ⟨hend, _⟩ := (simH_def H β (BasedPath.ofPath α)).mp (mkH_eq_iff.mp
      (congrArg ofWhisker (show mkWhisker H β = mkWhisker H (BasedPath.ofPath α) from
        hα_eq.trans (mkWhisker_ofPath H α).symm)))
    have h_end : BasedPath.endpoint β = x := hend.trans (BasedPath.endpoint_ofPath α)
    let βc : Path x₀ x := β.toPath.cast rfl h_end.symm
    have hβc_eq : mkWhiskerPath H βc = mkWhiskerPath H α :=
      (mkWhiskerPath_cast H β.toPath h_end.symm).trans hα_eq_to
    have h_sub_β : whiskerSetWh H β.toPath U ⊆ whiskerSetWh H α U := by
      rintro q ⟨y, γ', hγ'U, rfl⟩
      let γc : Path x y := γ'.cast h_end.symm rfl
      refine ⟨y, γc, fun _ ⟨t, ht⟩ ↦ ht ▸ hγ'U (mem_range_self t), ?_⟩
      have htr : β.toPath.trans γ' = βc.trans γc := by
        ext t; simp [βc, γc, Path.trans_apply]
      rw [htr]
      exact mkWhiskerPath_trans_congr hβc_eq γc
    obtain ⟨W, hW_open, hβW, hW_sub⟩ :=
      path_mem_preimage_whiskerSet_of_isHSLTSpace hH β.toPath hU
        (by change β.toPath 1 ∈ U; rw [β.toPath.target]; exact h_end ▸ hxU)
    refine Filter.mem_of_superset (hW_open.mem_nhds ?_)
      (fun δ hδ ↦ hpre_sub (h_sub_β (hW_sub δ hδ)))
    simpa [BasedPath.ofPath_toPath_self] using hβW
  · have hcont : Continuous (mkWhisker (x₀ := x₀) H) :=
      (whiskerTopology_eq_topTopology_iff H).mp htop
    rw [isHSLTSpace_def]
    intro x μ
    rw [isHSLTAt_def]
    intro y α U hU hxU
    have hcont_pre : Continuous (fun γ : LoopSpace y ↦
        mkWhiskerPath H (((μ.trans α).trans γ).trans α.symm)) := by
      let mapPath : LoopSpace y → BasedPath x₀ := fun γ ↦
        BasedPath.ofPath (((μ.trans α).trans γ).trans α.symm)
      have hmap : Continuous mapPath := Continuous.subtype_mk
        (continuous_induced_dom.comp (continuous_trans_loop_trans (μ.trans α) α.symm)) _
      have hcomp : (fun γ : LoopSpace y ↦
          mkWhiskerPath H (((μ.trans α).trans γ).trans α.symm)) =
          mkWhisker H ∘ mapPath := by
        ext γ
        have h1 : mkWhiskerPath H (((μ.trans α).trans γ).trans α.symm) =
            mkWhisker H (mapPath γ) :=
          (mkWhisker_ofPath H (((μ.trans α).trans γ).trans α.symm)).symm
        exact congrArg WhiskerEndpointSpace.val h1
      rw [hcomp]
      exact hcont.comp hmap
    have hnhds : mkWhiskerPath H (((μ.trans α).trans (Path.refl y)).trans α.symm) ∈
        whiskerSetWh H μ U := by
      refine mem_whiskerSetWh_iff.mpr ⟨x, Path.refl x, by rintro _ ⟨_, rfl⟩; exact hxU, ?_⟩
      refine mkWhiskerPath_eq_of_homotopic H ?_
      apply Path.Homotopic.Quotient.exact
      simp [Path.Homotopic.Quotient.trans_assoc]
    have hpre_nhds : (fun γ : LoopSpace y ↦
        mkWhiskerPath H (((μ.trans α).trans γ).trans α.symm)) ⁻¹' whiskerSetWh H μ U ∈
        𝓝 (Path.refl y : LoopSpace y) :=
      hcont_pre.continuousAt.preimage_mem_nhds
        ((isOpen_whiskerSetWh μ hU hxU).mem_nhds hnhds)
    obtain ⟨V, hV_open, hyV, hV_sub⟩ := exists_open_nhds_loop_mapsTo hpre_nhds
    refine ⟨V, hV_open, hyV, fun β hβV ↦ ?_⟩
    obtain ⟨z, δ_raw, hδ_raw, hδ_eq⟩ := mem_whiskerSetWh_iff.mp (hV_sub β hβV)
    have hz : z = x := by
      have h := congrArg endpointProjWh hδ_eq
      rw [endpointProjWh_mkWhiskerPath, endpointProjWh_mkWhiskerPath] at h
      exact h.symm
    subst hz
    refine ⟨δ_raw, hδ_raw, ?_⟩
    rw [mkWhiskerPath_eq_iff, loopOfPair_def, ← loopToFundamentalGroup_def,
      loopToFundamentalGroup_mem_conjSubgroup_iff]
    rw [mkWhiskerPath_eq_iff] at hδ_eq
    have h_eq : loopOfPair (((μ.trans α).trans β).trans α.symm) (μ.trans δ_raw) =
        loopToFundamentalGroup ((μ.trans (((α.trans β).trans α.symm).trans δ_raw.symm)).trans
          μ.symm) := by
      rw [loopOfPair_def, ← loopToFundamentalGroup_def]
      apply loopToFundamentalGroup_eq_of_homotopic
      apply Path.Homotopic.Quotient.exact
      simp [Path.trans_symm, Path.Homotopic.Quotient.trans_assoc]
    rwa [← h_eq]

/-- In a locally path-connected space `X`, if `IsHSLTSpace x₀ H` holds for a normal subgroup
`H ≤ FundamentalGroup X x₀`, then `whiskerTopology x₀ H = topTopology x₀ H`. -/
theorem whiskerTopology_eq_topTopology_of_isHSLTSpace [LocallyPathConnectedSpace X]
    {x₀ : X} {H : Subgroup (FundamentalGroup X x₀)} [H.Normal] (hH : IsHSLTSpace x₀ H) :
    whiskerTopology x₀ H = topTopology x₀ H :=
  isHSLTSpace_iff_whiskerTopology_eq_topTopology.mp hH

/-- For a locally path-connected space `X` and a normal subgroup `H ≤ FundamentalGroup X x₀`, `X`
is an `H`-SLT space if and only if
`whiskerTopology x (conjSubgroup H μ) = topTopology x (conjSubgroup H μ)` for every path
`μ : Path x₀ x`. -/
theorem isHSLTSpace_iff_forall_whiskerTopology_eq_topTopology [LocallyPathConnectedSpace X]
    {x₀ : X} {H : Subgroup (FundamentalGroup X x₀)} [H.Normal] :
    IsHSLTSpace x₀ H ↔
      ∀ (x : X) (μ : Path x₀ x),
        whiskerTopology x (conjSubgroup H μ) = topTopology x (conjSubgroup H μ) := by
  refine ⟨fun hH x μ ↦ isHSLTSpace_iff_whiskerTopology_eq_topTopology.mp (hH.conj μ), fun h ↦ ?_⟩
  have h0 := h x₀ (Path.refl x₀)
  rw [conjSubgroup_refl] at h0
  exact isHSLTSpace_iff_whiskerTopology_eq_topTopology.mpr h0

/-- In a locally path-connected `H`-SLT space for normal `H`, the canonical bijection
`TopEndpointSpace x₀ H → WhiskerEndpointSpace x₀ H` is a homeomorphism. -/
def topEndpointSpaceHomeomorphWhisker [LocallyPathConnectedSpace X]
    {x₀ : X} {H : Subgroup (FundamentalGroup X x₀)} [H.Normal] (hH : IsHSLTSpace x₀ H) :
    TopEndpointSpace x₀ H ≃ₜ WhiskerEndpointSpace x₀ H where
  toEquiv := ofTop.trans toWhisker
  continuous_toFun := by
    let _ := topTopology x₀ H
    let _ := whiskerTopology x₀ H
    have hcont : Continuous (mkWhisker (x₀ := x₀) H) :=
      (whiskerTopology_eq_topTopology_iff H).mp
        (whiskerTopology_eq_topTopology_of_isHSLTSpace hH)
    have hcomp : (ofTop.trans toWhisker : TopEndpointSpace x₀ H → WhiskerEndpointSpace x₀ H) ∘
        mkTop H = mkWhisker H := by
      ext α; rfl
    change Continuous (ofTop.trans toWhisker : TopEndpointSpace x₀ H → WhiskerEndpointSpace x₀ H)
    rw [(isQuotientMap_mkTop H).continuous_iff, hcomp]
    exact hcont
  continuous_invFun := continuous_toTop_comp_ofWhisker H

end Theorem31

/-! ### Basepoint fiber, quotient, and open-subset comparisons (Corollaries 3.2 and 3.3) -/

section Corollaries32And33
variable {X : Type*} [TopologicalSpace X]

/-- Canonical equivalence `TopFiber x₀ H x₀ ≃ WhiskerFiber x₀ H x₀`. -/
@[expose] def topFiberEquivWhiskerFiber (x₀ : X) (H : Subgroup (FundamentalGroup X x₀)) :
    TopFiber x₀ H x₀ ≃ WhiskerFiber x₀ H x₀ where
  toFun q := ⟨toWhisker (ofTop q.1), q.2⟩
  invFun q := ⟨toTop (ofWhisker q.1), q.2⟩
  left_inv q := Subtype.ext (toTop_ofTop q.1)
  right_inv q := Subtype.ext (toWhisker_ofWhisker q.1)

/-- Transport a subgroup `H ≤ FundamentalGroup X x₀` to `QTopFundamentalGroup X x₀`. -/
@[expose] def toQTopSubgroup {x₀ : X} (H : Subgroup (FundamentalGroup X x₀)) :
    Subgroup (QTopFundamentalGroup X x₀) := H.map toQTop.toMonoidHom

@[simp] theorem mem_toQTopSubgroup_iff {x₀ : X} (H : Subgroup (FundamentalGroup X x₀))
    (g : QTopFundamentalGroup X x₀) :
    g ∈ toQTopSubgroup H ↔ ofQTop g ∈ H := by
  change g ∈ H.map toQTop.toMonoidHom ↔ ofQTop g ∈ H
  rw [Subgroup.mem_map_equiv]; rfl

instance instNormalToQTopSubgroup {x₀ : X} (H : Subgroup (FundamentalGroup X x₀)) [H.Normal] :
    (toQTopSubgroup H).Normal :=
  ⟨fun x hx g ↦ by
    rw [mem_toQTopSubgroup_iff] at hx ⊢
    rw [map_mul, map_mul, map_inv]
    exact ‹H.Normal›.conj_mem _ hx (ofQTop g)⟩

/-- Canonical group isomorphism `(QTopFundamentalGroup X x₀ ⧸ toQTopSubgroup H) ≃*
(WhiskerFundamentalGroup X x₀ ⧸ toWhiskerSubgroup H)` for a normal subgroup `H`. -/
@[expose] def qtopQuotientMulEquivWhiskerQuotient (x₀ : X)
    (H : Subgroup (FundamentalGroup X x₀)) [H.Normal] :
    (QTopFundamentalGroup X x₀ ⧸ toQTopSubgroup H) ≃*
      (WhiskerFundamentalGroup X x₀ ⧸ toWhiskerSubgroup H) :=
  QuotientGroup.congr (toQTopSubgroup H) (toWhiskerSubgroup H) (ofQTop.trans toWhiskerGroup) (by
    ext g
    rw [Subgroup.mem_map]
    refine ⟨fun ⟨a, ha, hag⟩ ↦ ?_, fun hg ↦ ⟨toQTop (ofWhiskerGroup g), ?_, by simp⟩⟩
    · have ha' : ofQTop a ∈ H := (mem_toQTopSubgroup_iff H a).mp ha
      have hag' : toWhiskerGroup (ofQTop a) = g := hag
      rw [mem_toWhiskerSubgroup_iff, ← hag', ofWhiskerGroup_toWhiskerGroup]
      exact ha'
    · rw [mem_toQTopSubgroup_iff, ofQTop_toQTop]
      exact (mem_toWhiskerSubgroup_iff H g).mp hg)

/-- Canonical equivalence `(QTopFundamentalGroup X x₀ ⧸ toQTopSubgroup H) ≃
(WhiskerFundamentalGroup X x₀ ⧸ toWhiskerSubgroup H)` for any subgroup `H`. -/
@[expose] def qtopQuotientEquivWhiskerQuotient (x₀ : X)
    (H : Subgroup (FundamentalGroup X x₀)) :
    (QTopFundamentalGroup X x₀ ⧸ toQTopSubgroup H) ≃
      (WhiskerFundamentalGroup X x₀ ⧸ toWhiskerSubgroup H) :=
  Quotient.congr (ofQTop.toEquiv.trans toWhiskerGroup.toEquiv) fun a b ↦ by
    rw [QuotientGroup.leftRel_apply, QuotientGroup.leftRel_apply, mem_toQTopSubgroup_iff,
      mem_toWhiskerSubgroup_iff, map_mul, map_inv]
    rfl

private lemma continuous_qtopQuotientEquivWhiskerQuotient_symm (x₀ : X)
    (H : Subgroup (FundamentalGroup X x₀)) :
    Continuous (qtopQuotientEquivWhiskerQuotient x₀ H).symm := by
  have hpi : IsQuotientMap (QuotientGroup.mk :
      WhiskerFundamentalGroup X x₀ → WhiskerFundamentalGroup X x₀ ⧸ toWhiskerSubgroup H) :=
    QuotientGroup.isQuotientMap_mk _
  rw [hpi.continuous_iff]
  have hcont_base : Continuous (fun g : WhiskerFundamentalGroup X x₀ ↦
      toQTop (ofWhiskerGroup g)) := by
    have hwh : whiskerGroupTopology X x₀ ≤ qtopTopology X x₀ :=
      whiskerGroupTopology_le_qtopTopology X x₀
    let _ := qtopTopology X x₀
    rw [continuous_def]
    intro s hs
    rw [isOpen_induced_iff] at hs
    rcases hs with ⟨t, ht, rfl⟩
    have hpre : (fun x : WhiskerFundamentalGroup X x₀ ↦ toQTop (ofWhiskerGroup x)) ⁻¹'
        (ofQTop ⁻¹' t) = ofWhiskerGroup ⁻¹' t := by
      ext x; simp
    rw [hpre, ← isOpen_whiskerGroupTopology_iff]
    exact hwh _ ht
  change Continuous (QuotientGroup.mk ∘ (toQTop (x₀ := x₀) ∘ ofWhiskerGroup))
  exact QuotientGroup.continuous_mk.comp hcont_base

private lemma continuous_topFiberEquivWhiskerFiber_symm (x₀ : X)
    (H : Subgroup (FundamentalGroup X x₀)) :
    Continuous (topFiberEquivWhiskerFiber x₀ H).symm := by
  refine Continuous.subtype_mk ?_ _
  have hcomp : (fun q : WhiskerFiber x₀ H x₀ ↦ toTop (ofWhisker q.1)) =
      (fun p : WhiskerEndpointSpace x₀ H ↦ toTop (ofWhisker p)) ∘ Subtype.val := rfl
  exact (continuous_toTop_comp_ofWhisker H).comp continuous_subtype_val

private def qtopQuotientEquivTopFiber (x₀ : X) (H : Subgroup (FundamentalGroup X x₀)) :
    (QTopFundamentalGroup X x₀ ⧸ toQTopSubgroup H) ≃ TopFiber x₀ H x₀ :=
  ((qtopQuotientEquivWhiskerQuotient x₀ H).trans
    (whiskerQuotientHomeomorphFiber x₀ H).toEquiv).trans
    (topFiberEquivWhiskerFiber x₀ H).symm

private lemma qtopQuotientEquivTopFiber_mk (x₀ : X) (H : Subgroup (FundamentalGroup X x₀))
    (γ : LoopSpace x₀) :
    qtopQuotientEquivTopFiber x₀ H (QuotientGroup.mk (toQTop (loopToFundamentalGroup γ))) =
      mkTopFiber H γ := by
  dsimp [qtopQuotientEquivTopFiber]
  have h1 : qtopQuotientEquivWhiskerQuotient x₀ H
      (QuotientGroup.mk (toQTop (loopToFundamentalGroup γ))) =
      QuotientGroup.mk (toWhiskerGroup (loopToFundamentalGroup γ)) := rfl
  rw [h1, whiskerQuotientHomeomorphFiber_mk H γ]
  rfl

private lemma continuous_qtopQuotientEquivTopFiber (x₀ : X)
    (H : Subgroup (FundamentalGroup X x₀)) :
    Continuous (qtopQuotientEquivTopFiber x₀ H) := by
  have hpi : IsQuotientMap (QuotientGroup.mk ∘ toQTop ∘ loopToFundamentalGroup :
      LoopSpace x₀ → QTopFundamentalGroup X x₀ ⧸ toQTopSubgroup H) :=
    (QuotientGroup.isQuotientMap_mk _).comp (isQuotientMap_toQTop_comp_loop x₀)
  rw [hpi.continuous_iff]
  have hcomp : (fun γ : LoopSpace x₀ ↦ (qtopQuotientEquivTopFiber x₀ H
      (QuotientGroup.mk (toQTop (loopToFundamentalGroup γ)))).1) =
      mkTop H ∘ (fun γ : LoopSpace x₀ ↦ BasedPath.ofPath γ) := by
    funext γ
    rw [qtopQuotientEquivTopFiber_mk, coe_mkTopFiber]
    dsimp only [Function.comp_apply]
    apply ofTop.injective
    rw [ofTop_mkTopPath, ofTop_mkTop, mkH_ofPath]
  have hcont_val : Continuous (fun γ : LoopSpace x₀ ↦ (qtopQuotientEquivTopFiber x₀ H
      (QuotientGroup.mk (toQTop (loopToFundamentalGroup γ)))).1) := by
    rw [hcomp]
    exact (continuous_mkTop H).comp (Continuous.subtype_mk continuous_induced_dom _)
  exact Continuous.subtype_mk hcont_val _

private lemma path_mem_preimage_whiskerSet_of_loop_isHSLTAt
    [LocallyPathConnectedSpace X] {x₀ : X} {H : Subgroup (FundamentalGroup X x₀)} [H.Normal]
    (hSLT : IsHSLTAt x₀ H) (γ : LoopSpace x₀) {U_γ : Set X} (hU_γ : IsOpen U_γ) (hx₀U : x₀ ∈ U_γ)
    (β₀ : BasedPath x₀) (hβ₀ : mkWhisker H β₀ ∈ whiskerSetWh H γ U_γ) :
    ∃ W : Set (BasedPath x₀), IsOpen W ∧ β₀ ∈ W ∧
      ∀ β ∈ W, mkWhisker H β ∈ whiskerSetWh H γ U_γ := by
  rw [mkWhisker_eq_mkWhiskerPath, mem_whiskerSetWh_iff] at hβ₀
  obtain ⟨y, ρ, hρU, hβ₀_eq⟩ := hβ₀
  have hy_eq : y = BasedPath.endpoint β₀ := by
    have := congrArg endpointProjWh hβ₀_eq
    simpa only [endpointProjWh_mkWhiskerPath, BasedPath.endpoint_ofPath] using this.symm
  subst hy_eq
  have hyU : BasedPath.endpoint β₀ ∈ U_γ := ρ.target ▸ hρU ⟨1, rfl⟩
  obtain ⟨U_γ', hU_γ'_open, hx₀U', hγ_conj⟩ := (isHSLTAt_def H).mp hSLT γ.symm hU_γ hx₀U
  let α : Path x₀ (BasedPath.endpoint β₀) := β₀.toPath
  let α_pref : ∀ t : I, Path x₀ (α t) := fun t ↦ (α.subpath 0 t).cast α.source.symm rfl
  let α_sub : ∀ t : I, Path (α t) (BasedPath.endpoint β₀) :=
    fun t ↦ (α.subpath t 1).cast rfl α.target.symm
  have hO : ∀ t : I, ∃ O : Set X, IsOpen O ∧ α t ∈ O ∧
      ∀ η : Path (α t) (α t), range η ⊆ O →
        ∃ δ : Path (BasedPath.endpoint β₀) (BasedPath.endpoint β₀),
          (∃ δ₀ : Path x₀ x₀, range δ₀ ⊆ U_γ' ∧ δ.Homotopic ((α.symm.trans δ₀).trans α)) ∧
          mkWhiskerPath H (α.trans (((α_sub t).symm.trans η).trans (α_sub t))) =
            mkWhiskerPath H (α.trans δ) := fun t ↦ by
    obtain ⟨O, hO_open, hαO, htr⟩ := (isHSLTAt_def H).mp hSLT (α_pref t) hU_γ'_open hx₀U'
    refine ⟨O, hO_open, hαO, fun η hηO ↦ ?_⟩
    obtain ⟨δ₀, hδ₀U, hδ₀_eq⟩ := htr η hηO
    let δ : Path (BasedPath.endpoint β₀) (BasedPath.endpoint β₀) :=
      (α.symm.trans δ₀).trans α
    refine ⟨δ, ⟨δ₀, hδ₀U, .refl δ⟩, ?_⟩
    have hsplit : α.Homotopic ((α_pref t).trans (α_sub t)) := by
      apply Path.Homotopic.Quotient.exact
      have h01 : ((α.subpath 0 1).cast α.source.symm α.target.symm) = α := by
        ext s; simp
      conv_lhs => rw [← h01]
      exact (Path.Homotopic.Quotient.subpath_cast_trans α 0 t 1
        α.source.symm rfl α.target.symm).symm
    have hL : (α.trans (((α_sub t).symm.trans η).trans (α_sub t))).Homotopic
        ((((α_pref t).trans η).trans (α_pref t).symm).trans α) := by
      apply Path.Homotopic.Quotient.exact
      have hmk : Path.Homotopic.Quotient.mk α =
          (Path.Homotopic.Quotient.mk (α_pref t)).trans
            (Path.Homotopic.Quotient.mk (α_sub t)) := Quotient.sound hsplit
      have hsub : (Path.Homotopic.Quotient.mk (α_sub t)).symm =
          (Path.Homotopic.Quotient.mk α).symm.trans (Path.Homotopic.Quotient.mk (α_pref t)) := by
        rw [hmk, quotient_trans_symm, Path.Homotopic.Quotient.trans_assoc,
          Path.Homotopic.Quotient.symm_trans, Path.Homotopic.Quotient.trans_refl]
      simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm, hsub,
        Path.Homotopic.Quotient.trans_assoc]
      rw [← Path.Homotopic.Quotient.trans_assoc (Path.Homotopic.Quotient.mk α),
        Path.Homotopic.Quotient.trans_symm, Path.Homotopic.Quotient.refl_trans, hmk,
        ← Path.Homotopic.Quotient.trans_assoc (Path.Homotopic.Quotient.mk (α_pref t)).symm,
        Path.Homotopic.Quotient.symm_trans, Path.Homotopic.Quotient.refl_trans]
    have hR : (α.trans δ).Homotopic (δ₀.trans α) := by
      apply Path.Homotopic.Quotient.exact
      dsimp only [δ]
      simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm,
        Path.Homotopic.Quotient.trans_assoc]
      rw [← Path.Homotopic.Quotient.trans_assoc (Path.Homotopic.Quotient.mk α),
        Path.Homotopic.Quotient.trans_symm, Path.Homotopic.Quotient.refl_trans]
    exact (mkWhiskerPath_eq_of_homotopic H hL).trans
      ((mkWhiskerPath_trans_congr hδ₀_eq α).trans (mkWhiskerPath_eq_of_homotopic H hR.symm))
  obtain ⟨W, hW_open, hαW, hW_tr⟩ :=
    exists_open_nhds_basedPath_transfer α hU_γ hyU
      (fun δ ↦ ∃ δ₀ : Path x₀ x₀, range δ₀ ⊆ U_γ' ∧ δ.Homotopic ((α.symm.trans δ₀).trans α))
      ⟨Path.refl x₀, by rintro _ ⟨_, rfl⟩; exact hx₀U', by
        apply Path.Homotopic.Quotient.exact; simp⟩
      (fun η₁ η₂ ⟨δ₁, h₁, hhom₁⟩ ⟨δ₂, h₂, hhom₂⟩ ↦ ⟨δ₁.trans δ₂,
        by rw [Path.trans_range]; exact union_subset h₁ h₂, by
          apply Path.Homotopic.Quotient.exact
          have hq₁ : Path.Homotopic.Quotient.mk η₁ =
              Path.Homotopic.Quotient.mk ((α.symm.trans δ₁).trans α) := Quotient.sound hhom₁
          have hq₂ : Path.Homotopic.Quotient.mk η₂ =
              Path.Homotopic.Quotient.mk ((α.symm.trans δ₂).trans α) := Quotient.sound hhom₂
          simp only [Path.Homotopic.Quotient.mk_trans, hq₁, hq₂, Path.Homotopic.Quotient.mk_symm,
            Path.Homotopic.Quotient.trans_assoc]
          rw [← Path.Homotopic.Quotient.trans_assoc (Path.Homotopic.Quotient.mk α),
            Path.Homotopic.Quotient.trans_symm, Path.Homotopic.Quotient.refl_trans]⟩)
      hO
  refine ⟨W, hW_open, ?_, fun β hβW ↦ ?_⟩
  · simpa [α, BasedPath.ofPath_toPath_self] using hαW
  · obtain ⟨Δ, τ, ⟨Δ₀, hΔ₀U, hΔ_hom⟩, hτU, hβ_eq⟩ := hW_tr β hβW
    have hαΔ : mkWhiskerPath H (α.trans Δ) = mkWhiskerPath H (Δ₀.trans (γ.trans ρ)) := by
      have hhom₁ : (α.trans Δ).Homotopic (Δ₀.trans α) := by
        apply Path.Homotopic.Quotient.exact
        have hq : Path.Homotopic.Quotient.mk Δ =
            Path.Homotopic.Quotient.mk ((α.symm.trans Δ₀).trans α) := Quotient.sound hΔ_hom
        simp only [Path.Homotopic.Quotient.mk_trans, hq, Path.Homotopic.Quotient.mk_symm,
          Path.Homotopic.Quotient.trans_assoc]
        rw [← Path.Homotopic.Quotient.trans_assoc (Path.Homotopic.Quotient.mk α),
          Path.Homotopic.Quotient.trans_symm, Path.Homotopic.Quotient.refl_trans]
      refine (mkWhiskerPath_eq_of_homotopic H hhom₁).trans ?_
      rw [mkWhiskerPath_eq_iff]
      have hpair := mkWhiskerPath_eq_iff.mp hβ₀_eq
      have hhom₂ : ((Δ₀.trans α).trans (Δ₀.trans (γ.trans ρ)).symm).Homotopic
          ((Δ₀.trans (α.trans (γ.trans ρ).symm)).trans Δ₀.symm) := by
        apply Path.Homotopic.Quotient.exact
        simp [Path.trans_symm, Path.Homotopic.Quotient.trans_assoc]
      rw [loopOfPair_def, ← loopToFundamentalGroup_def,
        loopToFundamentalGroup_eq_of_homotopic hhom₂, loopToFundamentalGroup_trans,
        loopToFundamentalGroup_trans, loopToFundamentalGroup_symm]
      rw [loopOfPair_def, ← loopToFundamentalGroup_def] at hpair
      have hconj := ‹H.Normal›.conj_mem _ hpair (loopToFundamentalGroup Δ₀)⁻¹
      simpa only [inv_inv, mul_assoc] using hconj
    obtain ⟨δ_out, hδ_outU, hδ_out_eq⟩ := hγ_conj Δ₀ hΔ₀U
    have hΔγ : mkWhiskerPath H (Δ₀.trans γ) = mkWhiskerPath H (γ.trans δ_out) := by
      rw [mkWhiskerPath_eq_iff]
      have hhom₃ : ((Δ₀.trans γ).trans (γ.trans δ_out).symm).Homotopic
          ((γ.trans (((γ.symm.trans Δ₀).trans γ).trans δ_out.symm)).trans γ.symm) := by
        apply Path.Homotopic.Quotient.exact
        simp only [Path.trans_symm, Path.Homotopic.Quotient.mk_trans,
          Path.Homotopic.Quotient.mk_symm, Path.Homotopic.Quotient.trans_assoc]
        symm
        rw [← Path.Homotopic.Quotient.trans_assoc (Path.Homotopic.Quotient.mk γ),
          Path.Homotopic.Quotient.trans_symm, Path.Homotopic.Quotient.refl_trans]
      rw [loopOfPair_def, ← loopToFundamentalGroup_def,
        loopToFundamentalGroup_eq_of_homotopic hhom₃, loopToFundamentalGroup_trans,
        loopToFundamentalGroup_trans, loopToFundamentalGroup_symm]
      rw [mkWhiskerPath_eq_iff, loopOfPair_def, ← loopToFundamentalGroup_def] at hδ_out_eq
      have hconj := ‹H.Normal›.conj_mem _ hδ_out_eq (loopToFundamentalGroup γ)⁻¹
      simpa only [Path.symm_symm, inv_inv, mul_assoc] using hconj
    have hcomb : mkWhiskerPath H ((α.trans Δ).trans τ) =
        mkWhiskerPath H (γ.trans ((δ_out.trans ρ).trans τ)) := by
      refine (mkWhiskerPath_trans_congr hαΔ τ).trans ?_
      have hassoc₁ : ((Δ₀.trans (γ.trans ρ)).trans τ).Homotopic
          ((Δ₀.trans γ).trans (ρ.trans τ)) := by
        apply Path.Homotopic.Quotient.exact
        simp [Path.Homotopic.Quotient.trans_assoc]
      refine (mkWhiskerPath_eq_of_homotopic H hassoc₁).trans ?_
      refine (mkWhiskerPath_trans_congr hΔγ (ρ.trans τ)).trans ?_
      exact mkWhiskerPath_eq_of_homotopic H (by
        apply Path.Homotopic.Quotient.exact
        simp [Path.Homotopic.Quotient.trans_assoc])
    rw [mkWhisker_eq_mkWhiskerPath, hβ_eq, hcomb, mem_whiskerSetWh_iff]
    refine ⟨BasedPath.endpoint β, (δ_out.trans ρ).trans τ, ?_, rfl⟩
    rw [Path.trans_range, Path.trans_range]
    exact union_subset (union_subset hδ_outU hρU) hτU

/-- In a locally path-connected space `X` with a normal subgroup `H ≤ FundamentalGroup X x₀`, `X` is
`H`-SLT at `x₀` if and only if the canonical map
`topFiberEquivWhiskerFiber x₀ H : TopFiber x₀ H x₀ ≃ WhiskerFiber x₀ H x₀` is a homeomorphism. -/
theorem isHSLTAt_iff_isHomeomorph_topFiberEquivWhiskerFiber [LocallyPathConnectedSpace X]
    {x₀ : X} {H : Subgroup (FundamentalGroup X x₀)} [H.Normal] :
    IsHSLTAt x₀ H ↔ IsHomeomorph (topFiberEquivWhiskerFiber x₀ H) := by
  refine ⟨fun hSLT ↦ ?_, fun hhom ↦ ?_⟩
  · refine ⟨?_, IsOpenMap.of_inverse (continuous_topFiberEquivWhiskerFiber_symm x₀ H)
        (topFiberEquivWhiskerFiber x₀ H).right_inv (topFiberEquivWhiskerFiber x₀ H).left_inv,
      (topFiberEquivWhiskerFiber x₀ H).bijective⟩
    rw [continuous_def]
    intro S hS
    have hU_ex : ∀ γ : {γ : LoopSpace x₀ // mkWhiskerFiber H γ ∈ S},
        ∃ U : Set X, IsOpen U ∧ x₀ ∈ U ∧ whiskerFiberSet H γ.1 U ⊆ S := fun γ ↦ by
      obtain ⟨U, ⟨hU, hx₀⟩, hsub⟩ :=
        (hasBasis_nhds_mkWhiskerFiber_open H γ.1).mem_iff.mp (hS.mem_nhds γ.2)
      exact ⟨U, hU, hx₀, hsub⟩
    choose U_γ hU_open hx₀U hU_sub using hU_ex
    let T_wh : Set (WhiskerEndpointSpace x₀ H) :=
      ⋃ γ : {γ : LoopSpace x₀ // mkWhiskerFiber H γ ∈ S}, whiskerSetWh H γ.1 (U_γ γ)
    let T_top : Set (TopEndpointSpace x₀ H) := (fun p ↦ toWhisker (ofTop p)) ⁻¹' T_wh
    have hT_top_open : IsOpen T_top := by
      have hpre_eq : mkTop H ⁻¹' T_top = mkWhisker H ⁻¹' T_wh := rfl
      rw [← (isQuotientMap_mkTop H).isOpen_preimage, hpre_eq, isOpen_iff_mem_nhds]
      intro β₀ hβ₀
      rw [mem_preimage, mem_iUnion] at hβ₀
      obtain ⟨γ, hγ⟩ := hβ₀
      obtain ⟨W, hW_open, hβ₀W, hW_sub⟩ := path_mem_preimage_whiskerSet_of_loop_isHSLTAt
        hSLT γ.1 (hU_open γ) (hx₀U γ) β₀ hγ
      exact Filter.mem_of_superset (hW_open.mem_nhds hβ₀W)
        fun β hβW ↦ mem_iUnion.mpr ⟨γ, hW_sub β hβW⟩
    have hpre_fib : (topFiberEquivWhiskerFiber x₀ H) ⁻¹' S =
        (Subtype.val : TopFiber x₀ H x₀ → TopEndpointSpace x₀ H) ⁻¹' T_top := by
      ext q
      change topFiberEquivWhiskerFiber x₀ H q ∈ S ↔ toWhisker (ofTop q.1) ∈ T_wh
      let r : WhiskerFiber x₀ H x₀ := topFiberEquivWhiskerFiber x₀ H q
      change r ∈ S ↔ r.1 ∈ T_wh
      refine ⟨fun hr ↦ ?_, fun hr ↦ ?_⟩
      · obtain ⟨γ, hγ⟩ := exists_mkWhiskerFiber_eq H r
        rw [hγ]
        exact mem_iUnion.mpr ⟨⟨γ, hγ ▸ hr⟩, mem_whiskerSetWh_self H γ (hx₀U ⟨γ, hγ ▸ hr⟩)⟩
      · rw [mem_iUnion] at hr
        obtain ⟨γ, hγ⟩ := hr
        have hmem : r ∈ whiskerFiberSet H γ.1 (U_γ γ) := by
          rwa [← preimage_val_whiskerSetWh H γ.1 (U_γ γ)]
        exact hU_sub γ hmem
    rw [hpre_fib]
    exact hT_top_open.preimage continuous_subtype_val
  · rw [isHSLTAt_def]
    intro x α U hU hx₀U
    have hcont_qtop : Continuous (qtopQuotientEquivWhiskerQuotient x₀ H) := by
      have hcomp : (qtopQuotientEquivWhiskerQuotient x₀ H :
          QTopFundamentalGroup X x₀ ⧸ toQTopSubgroup H →
            WhiskerFundamentalGroup X x₀ ⧸ toWhiskerSubgroup H) =
          (whiskerQuotientHomeomorphFiber x₀ H).symm ∘
            (topFiberEquivWhiskerFiber x₀ H) ∘ (qtopQuotientEquivTopFiber x₀ H) := by
        ext q
        dsimp [qtopQuotientEquivTopFiber]
        simp
      rw [hcomp]
      exact (whiskerQuotientHomeomorphFiber x₀ H).symm.continuous.comp
        (hhom.continuous.comp (continuous_qtopQuotientEquivTopFiber x₀ H))
    have hcont : Continuous (fun γ : LoopSpace x₀ ↦ mkWhiskerFiber H γ) := by
      have hcomp : (fun γ : LoopSpace x₀ ↦ mkWhiskerFiber H γ) =
          (whiskerQuotientHomeomorphFiber x₀ H) ∘
            (qtopQuotientEquivWhiskerQuotient x₀ H) ∘
            QuotientGroup.mk ∘ toQTop ∘ loopToFundamentalGroup := by
        funext γ
        have h1 : qtopQuotientEquivWhiskerQuotient x₀ H
            (QuotientGroup.mk (toQTop (loopToFundamentalGroup γ))) =
            QuotientGroup.mk (toWhiskerGroup (loopToFundamentalGroup γ)) := rfl
        change mkWhiskerFiber H γ = whiskerQuotientHomeomorphFiber x₀ H
          (qtopQuotientEquivWhiskerQuotient x₀ H
            (QuotientGroup.mk (toQTop (loopToFundamentalGroup γ))))
        rw [h1, whiskerQuotientHomeomorphFiber_mk H γ]
      rw [hcomp]
      exact (whiskerQuotientHomeomorphFiber x₀ H).continuous.comp
        (hcont_qtop.comp (QuotientGroup.continuous_mk.comp
          (isQuotientMap_toQTop_comp_loop x₀).continuous))
    have hnhds : mkWhiskerFiber H ((α.trans (Path.refl x)).trans α.symm) ∈
        whiskerFiberSet H (Path.refl x₀) U := by
      refine mem_whiskerFiberSet_iff.mpr ⟨Path.refl x₀, by rintro _ ⟨_, rfl⟩; exact hx₀U, ?_⟩
      refine mkWhiskerFiber_eq_of_homotopic H ?_
      apply Path.Homotopic.Quotient.exact
      simp
    have hf_loop : Continuous (fun β : LoopSpace x ↦ (α.trans β).trans α.symm) := by fun_prop
    have hpre := (hcont.comp hf_loop).continuousAt.preimage_mem_nhds
      ((isOpen_whiskerFiberSet (Path.refl x₀) hU hx₀U).mem_nhds hnhds)
    obtain ⟨V, hV_open, hxV, hV_sub⟩ := exists_open_nhds_loop_mapsTo hpre
    refine ⟨V, hV_open, hxV, fun β hβV ↦ ?_⟩
    obtain ⟨γ, hγU, hγ_eq⟩ := mem_whiskerFiberSet_iff.mp (hV_sub β hβV)
    refine ⟨γ, hγU, Subtype.ext_iff.mp <| hγ_eq.trans (mkWhiskerFiber_eq_of_homotopic H ?_)⟩
    exact Path.Homotopic.refl_trans γ

/-- In a locally path-connected space `X` with a normal subgroup `H ≤ FundamentalGroup X x₀`, `X` is
`H`-SLT at `x₀` if and only if the canonical map
`QTopFundamentalGroup X x₀ ⧸ toQTopSubgroup H ≃ WhiskerFundamentalGroup X x₀ ⧸ toWhiskerSubgroup H`
is a homeomorphism. -/
theorem isHSLTAt_iff_isHomeomorph_qtopQuotientEquivWhiskerQuotient
    [LocallyPathConnectedSpace X] {x₀ : X} {H : Subgroup (FundamentalGroup X x₀)} [H.Normal] :
    IsHSLTAt x₀ H ↔ IsHomeomorph (qtopQuotientEquivWhiskerQuotient x₀ H) := by
  refine ⟨fun hSLT ↦ ?_, fun hhom ↦ ?_⟩
  · have hfib := isHSLTAt_iff_isHomeomorph_topFiberEquivWhiskerFiber.mp hSLT
    refine ⟨?_, IsOpenMap.of_inverse (continuous_qtopQuotientEquivWhiskerQuotient_symm x₀ H)
        (qtopQuotientEquivWhiskerQuotient x₀ H).right_inv
        (qtopQuotientEquivWhiskerQuotient x₀ H).left_inv,
      (qtopQuotientEquivWhiskerQuotient x₀ H).bijective⟩
    have hcomp : (qtopQuotientEquivWhiskerQuotient x₀ H :
        QTopFundamentalGroup X x₀ ⧸ toQTopSubgroup H →
          WhiskerFundamentalGroup X x₀ ⧸ toWhiskerSubgroup H) =
        (whiskerQuotientHomeomorphFiber x₀ H).symm ∘
          (topFiberEquivWhiskerFiber x₀ H) ∘ (qtopQuotientEquivTopFiber x₀ H) := by
      ext q; dsimp [qtopQuotientEquivTopFiber]; simp
    rw [hcomp]
    exact (whiskerQuotientHomeomorphFiber x₀ H).symm.continuous.comp
      (hfib.continuous.comp (continuous_qtopQuotientEquivTopFiber x₀ H))
  · rw [isHSLTAt_def]
    intro x α U hU hx₀U
    have hcont : Continuous (fun γ : LoopSpace x₀ ↦ mkWhiskerFiber H γ) := by
      have hcomp : (fun γ : LoopSpace x₀ ↦ mkWhiskerFiber H γ) =
          (whiskerQuotientHomeomorphFiber x₀ H) ∘
            (qtopQuotientEquivWhiskerQuotient x₀ H) ∘
            QuotientGroup.mk ∘ toQTop ∘ loopToFundamentalGroup := by
        funext γ
        have h1 : qtopQuotientEquivWhiskerQuotient x₀ H
            (QuotientGroup.mk (toQTop (loopToFundamentalGroup γ))) =
            QuotientGroup.mk (toWhiskerGroup (loopToFundamentalGroup γ)) := rfl
        change mkWhiskerFiber H γ = whiskerQuotientHomeomorphFiber x₀ H
          (qtopQuotientEquivWhiskerQuotient x₀ H
            (QuotientGroup.mk (toQTop (loopToFundamentalGroup γ))))
        rw [h1, whiskerQuotientHomeomorphFiber_mk H γ]
      rw [hcomp]
      exact (whiskerQuotientHomeomorphFiber x₀ H).continuous.comp
        (hhom.continuous.comp (QuotientGroup.continuous_mk.comp
          (isQuotientMap_toQTop_comp_loop x₀).continuous))
    have hnhds : mkWhiskerFiber H ((α.trans (Path.refl x)).trans α.symm) ∈
        whiskerFiberSet H (Path.refl x₀) U := by
      refine mem_whiskerFiberSet_iff.mpr ⟨Path.refl x₀, by rintro _ ⟨_, rfl⟩; exact hx₀U, ?_⟩
      refine mkWhiskerFiber_eq_of_homotopic H ?_
      apply Path.Homotopic.Quotient.exact
      simp
    have hf_loop : Continuous (fun β : LoopSpace x ↦ (α.trans β).trans α.symm) := by fun_prop
    have hpre := (hcont.comp hf_loop).continuousAt.preimage_mem_nhds
      ((isOpen_whiskerFiberSet (Path.refl x₀) hU hx₀U).mem_nhds hnhds)
    obtain ⟨V, hV_open, hxV, hV_sub⟩ := exists_open_nhds_loop_mapsTo hpre
    refine ⟨V, hV_open, hxV, fun β hβV ↦ ?_⟩
    obtain ⟨γ, hγU, hγ_eq⟩ := mem_whiskerFiberSet_iff.mp (hV_sub β hβV)
    refine ⟨γ, hγU, Subtype.ext_iff.mp <| hγ_eq.trans (mkWhiskerFiber_eq_of_homotopic H ?_)⟩
    exact Path.Homotopic.refl_trans γ

/-- Group structure on `TopFiber x₀ H x₀` transported from `WhiskerFiber x₀ H x₀` for a normal
subgroup `H`. -/
instance instGroupTopFiber (x₀ : X) (H : Subgroup (FundamentalGroup X x₀)) [H.Normal] :
    Group (TopFiber x₀ H x₀) :=
  let e := topFiberEquivWhiskerFiber x₀ H
  { mul := fun q₁ q₂ ↦ e.symm (e q₁ * e q₂)
    one := e.symm 1
    inv := fun q ↦ e.symm (e q)⁻¹
    mul_assoc := fun a b c ↦ by
      change e.symm (e (e.symm _) * e _) = e.symm (e _ * e (e.symm _)); simp [e, mul_assoc]
    one_mul := fun a ↦ by change e.symm (e (e.symm 1) * e a) = a; simp [e]
    mul_one := fun a ↦ by change e.symm (e a * e (e.symm 1)) = a; simp [e]
    inv_mul_cancel := fun a ↦ by change e.symm (e (e.symm _) * e a) = e.symm 1; simp [e] }

/-- Group isomorphism `TopFiber x₀ H x₀ ≃* WhiskerFiber x₀ H x₀` for a normal subgroup `H`. -/
@[expose] def topFiberMulEquivWhiskerFiber (x₀ : X)
    (H : Subgroup (FundamentalGroup X x₀)) [H.Normal] :
    TopFiber x₀ H x₀ ≃* WhiskerFiber x₀ H x₀ where
  toEquiv := topFiberEquivWhiskerFiber x₀ H
  map_mul' q₁ q₂ := by
    change topFiberEquivWhiskerFiber x₀ H
      ((topFiberEquivWhiskerFiber x₀ H).symm _) = _
    exact (topFiberEquivWhiskerFiber x₀ H).apply_symm_apply _

/-- If `H` is a normal subgroup of `FundamentalGroup X x₀` and `X` is `H`-SLT at `x₀` and locally
path-connected, then `QTopFundamentalGroup X x₀ ⧸ toQTopSubgroup H` is a topological group. -/
theorem isTopologicalGroup_qtopQuotient_of_isHSLTAt [LocallyPathConnectedSpace X] {x₀ : X}
    {H : Subgroup (FundamentalGroup X x₀)} [H.Normal] (hSLT : IsHSLTAt x₀ H) :
    IsTopologicalGroup (QTopFundamentalGroup X x₀ ⧸ toQTopSubgroup H) := by
  have _ : IsTopologicalGroup (WhiskerFundamentalGroup X x₀ ⧸ toWhiskerSubgroup H) :=
    isTopologicalGroup_whiskerQuotient_of_isHSLTAt hSLT
  have hhom := isHSLTAt_iff_isHomeomorph_qtopQuotientEquivWhiskerQuotient.mp hSLT
  have hind : IsInducing (qtopQuotientMulEquivWhiskerQuotient x₀ H) := by
    have hfun : (qtopQuotientMulEquivWhiskerQuotient x₀ H :
        QTopFundamentalGroup X x₀ ⧸ toQTopSubgroup H →
          WhiskerFundamentalGroup X x₀ ⧸ toWhiskerSubgroup H) =
        qtopQuotientEquivWhiskerQuotient x₀ H := by
      funext q; induction q using Quotient.inductionOn'; rfl
    rw [hfun]
    exact hhom.isEmbedding.isInducing
  exact Topology.IsInducing.isTopologicalGroup (qtopQuotientMulEquivWhiskerQuotient x₀ H) hind

/-- If `H` is a normal subgroup of `FundamentalGroup X x₀` and `X` is `H`-SLT at `x₀` and locally
path-connected, then `(p_H⁻¹(x₀))^top` is a topological group. -/
theorem isTopologicalGroup_topFiber_of_isHSLTAt [LocallyPathConnectedSpace X] {x₀ : X}
    {H : Subgroup (FundamentalGroup X x₀)} [H.Normal] (hSLT : IsHSLTAt x₀ H) :
    IsTopologicalGroup (TopFiber x₀ H x₀) := by
  have _ : IsTopologicalGroup (WhiskerFiber x₀ H x₀) :=
    isTopologicalGroup_whiskerFiber_of_isHSLTAt hSLT
  have hhom := isHSLTAt_iff_isHomeomorph_topFiberEquivWhiskerFiber.mp hSLT
  exact Topology.IsInducing.isTopologicalGroup (topFiberMulEquivWhiskerFiber x₀ H)
    hhom.isEmbedding.isInducing

/-- If `H` is a normal subgroup of `FundamentalGroup X x₀` and `X` is locally path-connected and
`H`-SLT at `x₀`, then any right `H`-saturated subset `U ⊆ FundamentalGroup X x₀` (meaning
`∀ h ∈ H, ∀ u ∈ U, u * h ∈ U`) is open in `whiskerGroupTopology X x₀` if and only if it is open in
`qtopTopology X x₀`. -/
theorem isOpen_whisker_iff_isOpen_qtop_of_mul_subset [LocallyPathConnectedSpace X] {x₀ : X}
    {H : Subgroup (FundamentalGroup X x₀)} [H.Normal] (hSLT : IsHSLTAt x₀ H)
    {U : Set (FundamentalGroup X x₀)} (hU_sat : ∀ h ∈ H, ∀ u ∈ U, u * h ∈ U) :
    IsOpen[whiskerGroupTopology X x₀] U ↔ IsOpen[qtopTopology X x₀] U := by
  refine ⟨fun hU_wh ↦ ?_, fun hU_qt ↦ whiskerGroupTopology_le_qtopTopology X x₀ U hU_qt⟩
  let π_wh : WhiskerFundamentalGroup X x₀ →
      (WhiskerFundamentalGroup X x₀ ⧸ toWhiskerSubgroup H) := QuotientGroup.mk
  let π_qt : QTopFundamentalGroup X x₀ →
      (QTopFundamentalGroup X x₀ ⧸ toQTopSubgroup H) := QuotientGroup.mk
  let V : Set (WhiskerFundamentalGroup X x₀ ⧸ toWhiskerSubgroup H) :=
    π_wh '' (ofWhiskerGroup ⁻¹' U)
  have hpre_wh : π_wh ⁻¹' V = ofWhiskerGroup ⁻¹' U := by
    ext g; simp only [mem_preimage, mem_image, V]
    constructor
    · rintro ⟨k, hkU, hmk⟩
      have hrel : (k⁻¹ * g : WhiskerFundamentalGroup X x₀) ∈ toWhiskerSubgroup H :=
        QuotientGroup.leftRel_apply.mp (Quotient.exact' hmk)
      rw [mem_toWhiskerSubgroup_iff, map_mul, map_inv] at hrel
      have hmul : ofWhiskerGroup k * ((ofWhiskerGroup k)⁻¹ * ofWhiskerGroup g) ∈ U :=
        hU_sat _ hrel _ hkU
      simpa [mul_assoc] using hmul
    · intro hgU; exact ⟨g, hgU, rfl⟩
  have hV_open : IsOpen V := by
    let _ : IsTopologicalGroup (WhiskerFundamentalGroup X x₀ ⧸ toWhiskerSubgroup H) :=
      isTopologicalGroup_whiskerQuotient_of_isHSLTAt hSLT
    rw [← (QuotientGroup.isQuotientMap_mk (toWhiskerSubgroup H)).isOpen_preimage, hpre_wh]
    exact isOpen_whiskerGroupTopology_iff.mp hU_wh
  have hpre_qt_open : IsOpen ((qtopQuotientEquivWhiskerQuotient x₀ H) ⁻¹' V) :=
    (isHSLTAt_iff_isHomeomorph_qtopQuotientEquivWhiskerQuotient.mp hSLT).continuous.isOpen_preimage
      V hV_open
  rw [isOpen_qtopTopology_iff]
  have h_eq_pre : loopToFundamentalGroup ⁻¹' U =
      (qtopQuotientEquivWhiskerQuotient x₀ H ∘ π_qt ∘ toQTop ∘ loopToFundamentalGroup) ⁻¹' V := by
    ext γ
    simp only [mem_preimage, Function.comp_apply]
    change loopToFundamentalGroup γ ∈ U ↔
      π_wh (toWhiskerGroup (loopToFundamentalGroup γ)) ∈ V
    have hmem : π_wh (toWhiskerGroup (loopToFundamentalGroup γ)) ∈ V ↔
        toWhiskerGroup (loopToFundamentalGroup γ) ∈ π_wh ⁻¹' V := Iff.rfl
    rw [hmem, hpre_wh, mem_preimage, ofWhiskerGroup_toWhiskerGroup]
  rw [h_eq_pre]
  exact hpre_qt_open.preimage
    (QuotientGroup.continuous_mk.comp (isQuotientMap_toQTop_comp_loop x₀).continuous)

/-- Every subgroup `K` containing a normal subgroup `H` is open in `whiskerGroupTopology X x₀` if
and only if it is open in `qtopTopology X x₀` whenever `X` is locally path-connected and `H`-SLT
at `x₀`. -/
theorem isOpen_whisker_iff_isOpen_qtop_of_subgroup_le [LocallyPathConnectedSpace X] {x₀ : X}
    {H K : Subgroup (FundamentalGroup X x₀)} [H.Normal] (hSLT : IsHSLTAt x₀ H) (hHK : H ≤ K) :
    IsOpen[whiskerGroupTopology X x₀] (K : Set (FundamentalGroup X x₀)) ↔
      IsOpen[qtopTopology X x₀] (K : Set (FundamentalGroup X x₀)) :=
  isOpen_whisker_iff_isOpen_qtop_of_mul_subset hSLT fun _ hh _ hu ↦ K.mul_mem hu (hHK hh)

end Corollaries32And33

end Papers.arxiv_1704_07408
