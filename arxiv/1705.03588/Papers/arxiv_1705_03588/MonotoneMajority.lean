module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shuichi Hirahara, "A Duality Between
   Depth-Three Formulas and Approximation by Depth-Two", arXiv:1705.03588,
   https://arxiv.org/abs/1705.03588. Original paper copyright (c) 2017 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1705_03588.HardDistributions
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.MeanInequalities
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Zykov's Clique-Counting Theorem and Monotone Bottom-Fan-In-2 Majority Bounds (Section 3)

Proves Zykov's clique-counting generalization of Turán's theorem (Zykov 1949; Cutler–Radcliffe
2011) under standard Lean axioms and applies it with the Duality Theorem (`Duality.lean`) and
Proposition 8 (`HardDistributions.lean`) to prove `Proposition \ref{prop:monotonemaj}`:
the minimum size of depth-three monotone circuits with bottom fan-in `2` computing `MAJ_n` is
`Θ̃(2^{n/2})`.
-/

public section

namespace Papers.arxiv_1705_03588

open Finset Cslib Cslib.Logic.PL Cslib.BitString PaperLib.Circuit

/-! ### Zykov's Clique-Counting Theorem -/

section Zykov

section ZykovGraph

variable {V : Type*} [DecidableEq V]

/-- Zykov symmetrization: replace the neighborhood of `dst` with that of a non-adjacent `src`. -/
private def zykovClone (G : SimpleGraph V) (src dst : V) : SimpleGraph V where
  Adj a b :=
    a ≠ b ∧
      if a = dst then G.Adj src b
      else if b = dst then G.Adj a src
      else G.Adj a b
  symm := ⟨fun a b h ↦ by
    refine ⟨h.1.symm, ?_⟩
    by_cases ha : a = dst
    · subst ha
      have hb : b ≠ a := h.1.symm
      simpa [hb] using (by simpa using h.2 : G.Adj src b).symm
    · by_cases hb : b = dst
      · subst hb
        simpa [ha] using (by simpa [ha] using h.2 : G.Adj a src).symm
      · simpa [ha, hb] using (by simpa [ha, hb] using h.2 : G.Adj a b).symm⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

private theorem zykovClone_cliqueFree {G : SimpleGraph V} {r : ℕ}
    (hfree : G.CliqueFree (r + 1)) {src dst : V} :
    (zykovClone G src dst).CliqueFree (r + 1) := by
  intro S hS
  by_cases hdst : dst ∈ S
  · rcases eq_or_ne dst src with rfl | hne'
    · refine hfree S ⟨fun a ha b hb hab ↦ ?_, hS.2⟩
      have hadj := hS.1 ha hb hab
      by_cases ha' : a = dst
      · subst ha'; simpa [hab.symm] using hadj.2
      · by_cases hb' : b = dst
        · subst hb'; simpa [ha'] using hadj.2
        · simpa [ha', hb'] using hadj.2
    · have hnsrc : src ∉ S := fun hsrc ↦ by
        have hadj := hS.1 hdst hsrc hne'
        exact G.loopless.irrefl src (by simpa [zykovClone, hne'] using hadj.2)
      let S' : Finset V := insert src (S.erase dst)
      have hcard : S'.card = r + 1 := by
        rw [card_insert_of_notMem (fun h ↦ hnsrc (mem_erase.mp h).2), card_erase_of_mem hdst, hS.2]
        omega
      refine hfree S' ⟨?_, hcard⟩
      intro a ha b hb hab
      rcases mem_insert.mp ha with rfl | ha' <;> rcases mem_insert.mp hb with rfl | hb'
      · exact (hab rfl).elim
      · have hbdst : b ≠ dst := (mem_erase.mp hb').1
        have hadj := hS.1 hdst (mem_erase.mp hb').2 hbdst.symm
        simpa [zykovClone] using hadj.2
      · have hadst : a ≠ dst := (mem_erase.mp ha').1
        have hadj := hS.1 (mem_erase.mp ha').2 hdst hadst
        simpa [zykovClone, hadst] using hadj.2
      · have hadst : a ≠ dst := (mem_erase.mp ha').1
        have hbdst : b ≠ dst := (mem_erase.mp hb').1
        have hadj := hS.1 (mem_erase.mp ha').2 (mem_erase.mp hb').2 hab
        simpa [zykovClone, hadst, hbdst] using hadj.2
  · refine hfree S ⟨fun a ha b hb hab ↦ ?_, hS.2⟩
    have hadst : a ≠ dst := fun h ↦ hdst (h ▸ ha)
    have hbdst : b ≠ dst := fun h ↦ hdst (h ▸ hb)
    have hadj := hS.1 ha hb hab
    simpa [zykovClone, hadst, hbdst] using hadj.2

/-- Deleting a single edge `{u, w}` from `G`. -/
private def deleteEdge (G : SimpleGraph V) (u w : V) : SimpleGraph V where
  Adj a b := G.Adj a b ∧ ¬((a = u ∧ b = w) ∨ (a = w ∧ b = u))
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, fun h' ↦ h.2 (h'.elim (fun p ↦ Or.inr ⟨p.2, p.1⟩)
    (fun p ↦ Or.inl ⟨p.2, p.1⟩))⟩⟩
  loopless := ⟨fun a h ↦ G.loopless.irrefl a h.1⟩

end ZykovGraph

section ZykovCount

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Number of `k`-cliques in a finite simple graph `G`. -/
private noncomputable def numCliques (G : SimpleGraph V) (k : ℕ) : ℕ := by
  classical
  exact #{S : Finset V | G.IsNClique k S}

/-- Number of `k`-cliques in `G` containing a vertex `x`. -/
private noncomputable def degCliques (G : SimpleGraph V) (k : ℕ) (x : V) : ℕ := by
  classical
  exact #{S : Finset V | G.IsNClique k S ∧ x ∈ S}

/-- Number of `k`-cliques in `G` containing both `x` and `y`. -/
private noncomputable def degCliques2 (G : SimpleGraph V) (k : ℕ) (x y : V) : ℕ := by
  classical
  exact #{S : Finset V | G.IsNClique k S ∧ x ∈ S ∧ y ∈ S}

private theorem numCliques_zykovClone {G : SimpleGraph V} {k : ℕ} {src dst : V}
    (hne : src ≠ dst) (hnadj : ¬G.Adj src dst) :
    numCliques (zykovClone G src dst) k + degCliques G k dst =
      numCliques G k + degCliques G k src := by
  classical
  set H := zykovClone G src dst
  have hsplitH : numCliques H k =
      #{S : Finset V | H.IsNClique k S ∧ dst ∉ S} + #{S : Finset V | H.IsNClique k S ∧
        dst ∈ S} := by
    rw [numCliques]
    have h1 := card_filter_add_card_filter_not (s := univ.filter fun S : Finset V ↦ H.IsNClique k S)
      (fun S ↦ dst ∈ S)
    simp only [filter_filter] at h1
    omega
  have hsplitG : numCliques G k =
      #{S : Finset V | G.IsNClique k S ∧ dst ∉ S} + degCliques G k dst := by
    rw [numCliques, degCliques]
    have h1 := card_filter_add_card_filter_not (s := univ.filter fun S : Finset V ↦ G.IsNClique k S)
      (fun S ↦ dst ∈ S)
    simp only [filter_filter] at h1
    omega
  have havoid : #{S : Finset V | H.IsNClique k S ∧ dst ∉ S} =
      #{S : Finset V | G.IsNClique k S ∧ dst ∉ S} := by
    congr 1; ext S
    simp only [mem_filter, mem_univ, true_and]
    refine and_congr_left fun hndst ↦ ?_
    constructor <;> intro hS
    · refine ⟨fun a ha b hb hab ↦ ?_, hS.2⟩
      have hadst : a ≠ dst := fun h ↦ hndst (h ▸ ha)
      have hbdst : b ≠ dst := fun h ↦ hndst (h ▸ hb)
      simpa [H, zykovClone, hadst, hbdst] using (hS.1 ha hb hab).2
    · refine ⟨fun a ha b hb hab ↦ ?_, hS.2⟩
      have hadst : a ≠ dst := fun h ↦ hndst (h ▸ ha)
      have hbdst : b ≠ dst := fun h ↦ hndst (h ▸ hb)
      exact ⟨hab, by simp [hadst, hbdst, hS.1 ha hb hab]⟩
  have hhit : #{S : Finset V | H.IsNClique k S ∧ dst ∈ S} = degCliques G k src := by
    rw [degCliques]
    refine card_nbij (fun S ↦ insert src (S.erase dst)) ?_ ?_ ?_
    · intro S hS
      obtain ⟨hHS, hdst⟩ := (mem_filter.mp hS).2
      have hnsrc : src ∉ S := fun hsrc ↦ by
        have hadj := hHS.1 hdst hsrc hne.symm
        exact G.loopless.irrefl src (by simpa [H, zykovClone] using hadj.2)
      refine mem_filter.mpr ⟨mem_univ _, ⟨?_, ?_⟩, mem_insert_self _ _⟩
      · intro a ha b hb hab
        rcases mem_insert.mp ha with rfl | ha' <;> rcases mem_insert.mp hb with rfl | hb'
        · exact (hab rfl).elim
        · have hadj := hHS.1 hdst (mem_erase.mp hb').2 (mem_erase.mp hb').1.symm
          simpa [H, zykovClone] using hadj.2
        · have hadj := hHS.1 (mem_erase.mp ha').2 hdst (mem_erase.mp ha').1
          simpa [H, zykovClone, (mem_erase.mp ha').1] using hadj.2
        · have hadj := hHS.1 (mem_erase.mp ha').2 (mem_erase.mp hb').2 hab
          simpa [H, zykovClone, (mem_erase.mp ha').1, (mem_erase.mp hb').1] using hadj.2
      · rw [card_insert_of_notMem (fun h ↦ hnsrc (mem_erase.mp h).2), card_erase_of_mem hdst,
          hHS.2]
        have h1 : 1 ≤ k := hHS.2 ▸ card_pos.mpr ⟨dst, hdst⟩
        omega
    · intro S₁ hS₁ S₂ hS₂ heq
      obtain ⟨hHS₁, hdst₁⟩ := (mem_filter.mp hS₁).2
      obtain ⟨hHS₂, hdst₂⟩ := (mem_filter.mp hS₂).2
      have hnsrc₁ : src ∉ S₁ := fun hsrc ↦
        G.loopless.irrefl src (by simpa [H, zykovClone] using (hHS₁.1 hdst₁ hsrc hne.symm).2)
      have hnsrc₂ : src ∉ S₂ := fun hsrc ↦
        G.loopless.irrefl src (by simpa [H, zykovClone] using (hHS₂.1 hdst₂ hsrc hne.symm).2)
      ext x
      by_cases hx : x = dst
      · subst hx; simp [hdst₁, hdst₂]
      · by_cases hxs : x = src
        · subst hxs; simp [hnsrc₁, hnsrc₂]
        · have := congrArg (x ∈ ·) heq
          simpa [hx, hxs] using this
    · intro T hT
      obtain ⟨hGT, hsrc⟩ := (mem_filter.mp hT).2
      have hndst : dst ∉ T := fun hdst ↦ hnadj (hGT.1 hsrc hdst hne)
      let S : Finset V := insert dst (T.erase src)
      refine ⟨S, mem_filter.mpr ⟨mem_univ _, ⟨?_, ?_⟩, mem_insert_self _ _⟩, ?_⟩
      · intro a ha b hb hab
        rcases mem_insert.mp ha with haEq | ha' <;> rcases mem_insert.mp hb with hbEq | hb'
        · exact (hab (haEq.trans hbEq.symm)).elim
        · rw [haEq] at hab ⊢
          exact ⟨hab, by simp [hGT.1 hsrc (mem_erase.mp hb').2 (mem_erase.mp hb').1.symm]⟩
        · have hadst : a ≠ dst := fun h ↦ hndst (h ▸ (mem_erase.mp ha').2)
          rw [hbEq] at hab ⊢
          exact ⟨hab, by simp [hadst, hGT.1 (mem_erase.mp ha').2 hsrc (mem_erase.mp ha').1]⟩
        · have hadst : a ≠ dst := fun h ↦ hndst (h ▸ (mem_erase.mp ha').2)
          have hbdst : b ≠ dst := fun h ↦ hndst (h ▸ (mem_erase.mp hb').2)
          exact ⟨hab, by simp [hadst, hbdst,
            hGT.1 (mem_erase.mp ha').2 (mem_erase.mp hb').2 hab]⟩
      · rw [card_insert_of_notMem (fun h ↦ hndst (mem_erase.mp h).2), card_erase_of_mem hsrc, hGT.2]
        have h1 : 1 ≤ k := hGT.2 ▸ card_pos.mpr ⟨src, hsrc⟩
        omega
      · ext x
        by_cases hxs : x = src
        · subst hxs; simp [S, hsrc]
        · by_cases hxd : x = dst
          · subst hxd; simp [S, hndst, hne.symm]
          · simp [S, hxs, hxd]
  omega

end ZykovCount

/-- **Zykov's Theorem (1949)** for `r`-cliques in a `K_{r+1}`-free graph on `m` vertices:
there is a partition of `V` into at most `r` parts whose product of sizes bounds the number of
`r`-cliques in `G`. In particular, when `1 ≤ r`, `numCliques G r ≤ ((Fintype.card V : ℝ) / r)^r`. -/
theorem card_isNClique_le_div_pow_of_cliqueFree {V : Type*} [Fintype V] {G : SimpleGraph V} {r : ℕ}
    [DecidablePred (G.IsNClique r)] (hr : 1 ≤ r) (hfree : G.CliqueFree (r + 1)) :
    (#(univ.filter fun S : Finset V ↦ G.IsNClique r S) : ℝ) ≤
      ((Fintype.card V : ℝ) / (r : ℝ)) ^ r := by
  classical
  -- Step 1: Among all `K_{r+1}`-free graphs on `V`, pick `H` maximizing `numCliques H r`, and
  -- among maximizers, minimizing `#H.edgeFinset`.
  let validG : Finset (SimpleGraph V) := univ.filter fun H : SimpleGraph V ↦ H.CliqueFree (r + 1)
  have hGmem : G ∈ validG := mem_filter.mpr ⟨mem_univ _, hfree⟩
  obtain ⟨H₀, hH₀mem, hmaxC⟩ := validG.exists_max_image (fun H ↦ numCliques H r) ⟨G, hGmem⟩
  let maxVal := numCliques H₀ r
  let bestG : Finset (SimpleGraph V) := validG.filter fun H ↦ numCliques H r = maxVal
  have hH₀best : H₀ ∈ bestG := mem_filter.mpr ⟨hH₀mem, rfl⟩
  obtain ⟨H, hHbest, hminE⟩ := bestG.exists_min_image (fun H ↦ #H.edgeFinset) ⟨H₀, hH₀best⟩
  have hHfree : H.CliqueFree (r + 1) := (mem_filter.mp (mem_filter.mp hHbest).1).2
  have hHmax : numCliques H r = maxVal := (mem_filter.mp hHbest).2
  have hGleH : numCliques G r ≤ numCliques H r := hHmax.symm ▸ hmaxC G hGmem
  -- Step 2: Prove non-adjacency in `H` is transitive (so `H` is complete multipartite).
  have htrans : ∀ u v w : V, ¬H.Adj u v → ¬H.Adj v w → ¬H.Adj u w := by
    intro u v w huv hvw huw
    have huvNe : u ≠ v := fun h ↦ by subst h; exact hvw huw
    have hvwNe : v ≠ w := fun h ↦ by subst h; exact huv huw
    have huwNe : u ≠ w := H.ne_of_adj huw
    -- First rule out `degCliques H r u > degCliques H r v` and `degCliques H r w > degCliques H r
    -- v`.
    have hleU : degCliques H r u ≤ degCliques H r v := by
      by_contra hgt
      let H' := zykovClone H u v
      have hH'free : H'.CliqueFree (r + 1) := zykovClone_cliqueFree hHfree
      have hH'mem : H' ∈ validG := mem_filter.mpr ⟨mem_univ _, hH'free⟩
      have hH'le : numCliques H' r ≤ numCliques H r := hHmax.symm ▸ hmaxC H' hH'mem
      have hEq := numCliques_zykovClone (k := r) huvNe huv
      dsimp only [H'] at hH'le
      omega
    have hleW : degCliques H r w ≤ degCliques H r v := by
      by_contra hgt
      let H' := zykovClone H w v
      have hH'free : H'.CliqueFree (r + 1) := zykovClone_cliqueFree hHfree
      have hH'mem : H' ∈ validG := mem_filter.mpr ⟨mem_univ _, hH'free⟩
      have hH'le : numCliques H' r ≤ numCliques H r := hHmax.symm ▸ hmaxC H' hH'mem
      have hEq := numCliques_zykovClone (k := r) hvwNe.symm (fun h ↦ hvw h.symm)
      dsimp only [H'] at hH'le
      omega
    -- Check whether any `r`-clique of `H` contains both `u` and `w`.
    by_cases hpair : degCliques2 H r u w = 0
    · -- Delete edge `{u, w}`: preserves `CliqueFree` and `numCliques`, strictly reduces edges!
      let H' := deleteEdge H u w
      have hH'le : H' ≤ H := fun _ _ h ↦ h.1
      have hH'free : H'.CliqueFree (r + 1) := fun S hS ↦
        hHfree S ⟨fun a ha b hb hab ↦ hH'le (hS.1 ha hb hab), hS.2⟩
      have hH'clq : numCliques H' r = numCliques H r := by
        rw [numCliques, numCliques]
        congr 1; ext S
        simp only [mem_filter, mem_univ, true_and]
        constructor
        · intro hS; exact ⟨fun a ha b hb hab ↦ hH'le (hS.1 ha hb hab), hS.2⟩
        · intro hS
          refine ⟨fun a ha b hb hab ↦ ⟨hS.1 ha hb hab, ?_⟩, hS.2⟩
          rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
          · have hpos : 0 < degCliques2 H r a b :=
              card_pos.mpr ⟨S, mem_filter.mpr ⟨mem_univ _, hS, ha, hb⟩⟩
            omega
          · have hpos : 0 < degCliques2 H r b a :=
              card_pos.mpr ⟨S, mem_filter.mpr ⟨mem_univ _, hS, hb, ha⟩⟩
            omega
      have hH'best : H' ∈ bestG :=
        mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, hH'free⟩, hH'clq.trans hHmax⟩
      have hEsub : H'.edgeFinset ⊂ H.edgeFinset := by
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨fun e he ↦ SimpleGraph.mem_edgeFinset.mpr
          (SimpleGraph.edgeSet_mono hH'le (SimpleGraph.mem_edgeFinset.mp he)), ?_⟩
        intro heq
        have hmem : s(u, w) ∈ H.edgeFinset := SimpleGraph.mem_edgeFinset.mpr huw
        rw [← heq, SimpleGraph.mem_edgeFinset] at hmem
        exact hmem.2 (Or.inl ⟨rfl, rfl⟩)
      have hlt : #H'.edgeFinset < #H.edgeFinset := card_lt_card hEsub
      have hge := hminE H' hH'best
      omega
    · -- `degCliques2 H r u w > 0`: double clone `v` onto `u` and `w` strictly increases cliques!
      have hpairPos : 0 < degCliques2 H r u w := Nat.pos_of_ne_zero hpair
      let H₁ := zykovClone H v u
      have hH₁free : H₁.CliqueFree (r + 1) := zykovClone_cliqueFree hHfree
      have hH₁nadj : ¬H₁.Adj v w := by
        intro hadj
        have : H.Adj v w := by simpa [H₁, zykovClone, huvNe.symm, huwNe.symm] using hadj.2
        exact hvw this
      let H₂ := zykovClone H₁ v w
      have hH₂free : H₂.CliqueFree (r + 1) := zykovClone_cliqueFree hH₁free
      have hH₂mem : H₂ ∈ validG := mem_filter.mpr ⟨mem_univ _, hH₂free⟩
      have hH₂le : numCliques H₂ r ≤ numCliques H r := hHmax.symm ▸ hmaxC H₂ hH₂mem
      have hEq1 : numCliques H₁ r + degCliques H r u = numCliques H r + degCliques H r v :=
        numCliques_zykovClone (k := r) huvNe.symm (fun h ↦ huv h.symm)
      have hEq2 : numCliques H₂ r + degCliques H₁ r w = numCliques H₁ r + degCliques H₁ r v :=
        numCliques_zykovClone (k := r) hvwNe hH₁nadj
      -- In `H₁ = zykovClone H v u`, `degCliques H₁ r v = degCliques H r v` (since `u` is non-adj to
      -- `v` in both!).
      have hdegV : degCliques H₁ r v = degCliques H r v := by
        rw [degCliques, degCliques]
        congr 1; ext S
        simp only [mem_filter, mem_univ, true_and]
        refine and_congr_left fun hvS ↦ ?_
        constructor <;> intro hS
        · have huNot : u ∉ S := fun huS ↦
            H.loopless.irrefl v (by simpa [H₁, zykovClone, huvNe] using (hS.1 huS hvS huvNe).2)
          refine ⟨fun a ha b hb hab ↦ ?_, hS.2⟩
          have hau : a ≠ u := fun h ↦ huNot (h ▸ ha)
          have hbu : b ≠ u := fun h ↦ huNot (h ▸ hb)
          simpa [H₁, zykovClone, hau, hbu] using (hS.1 ha hb hab).2
        · have huNot : u ∉ S := fun huS ↦ huv (hS.1 huS hvS huvNe)
          refine ⟨fun a ha b hb hab ↦ ?_, hS.2⟩
          have hau : a ≠ u := fun h ↦ huNot (h ▸ ha)
          have hbu : b ≠ u := fun h ↦ huNot (h ▸ hb)
          exact ⟨hab, by simp [hau, hbu, hS.1 ha hb hab]⟩
      -- In `H₁`, no `r`-clique contains both `u` and `w` (since `¬H.Adj v w`, so `¬H₁.Adj u w`!),
      -- hence `degCliques H₁ r w + degCliques2 H r u w = degCliques H r w`!
      have hdegW : degCliques H₁ r w + degCliques2 H r u w = degCliques H r w := by
        have hnoUW : ∀ S : Finset V, H₁.IsNClique r S → w ∈ S → u ∉ S := by
          intro S hS hwS huS
          have hadj := hS.1 huS hwS huwNe
          exact hvw (by simpa [H₁, zykovClone, huwNe] using hadj.2)
        have h1 : degCliques H₁ r w = #{S : Finset V | H.IsNClique r S ∧ w ∈ S ∧ u ∉ S} := by
          rw [degCliques]
          congr 1; ext S
          simp only [mem_filter, mem_univ, true_and]
          constructor
          · rintro ⟨hS, hwS⟩
            have huNot := hnoUW S hS hwS
            refine ⟨⟨fun a ha b hb hab ↦ ?_, hS.2⟩, hwS, huNot⟩
            have hau : a ≠ u := fun h ↦ huNot (h ▸ ha)
            have hbu : b ≠ u := fun h ↦ huNot (h ▸ hb)
            simpa [H₁, zykovClone, hau, hbu] using (hS.1 ha hb hab).2
          · rintro ⟨hS, hwS, huNot⟩
            refine ⟨⟨fun a ha b hb hab ↦ ?_, hS.2⟩, hwS⟩
            have hau : a ≠ u := fun h ↦ huNot (h ▸ ha)
            have hbu : b ≠ u := fun h ↦ huNot (h ▸ hb)
            exact ⟨hab, by simp [hau, hbu, hS.1 ha hb hab]⟩
        rw [h1, degCliques, degCliques2]
        have hsp := card_filter_add_card_filter_not
          (s := univ.filter fun S : Finset V ↦ H.IsNClique r S ∧ w ∈ S) (fun S ↦ u ∈ S)
        simp only [filter_filter] at hsp
        have hEqA : (univ.filter fun S : Finset V ↦ (H.IsNClique r S ∧ w ∈ S) ∧ u ∈ S) =
            (univ.filter fun S : Finset V ↦ H.IsNClique r S ∧ u ∈ S ∧ w ∈ S) := by
          ext S; simp only [mem_filter, mem_univ, true_and]; tauto
        have hEqB : (univ.filter fun S : Finset V ↦ (H.IsNClique r S ∧ w ∈ S) ∧ u ∉ S) =
            (univ.filter fun S : Finset V ↦ H.IsNClique r S ∧ w ∈ S ∧ u ∉ S) := by
          ext S; simp only [mem_filter, mem_univ, true_and]; tauto
        rw [hEqA, hEqB] at hsp
        omega
      omega
  -- Step 3: Non-adjacency in `H` is an equivalence relation; partition `V` into `t ≤ r` classes.
  let cls (v : V) : Finset V := univ.filter fun w ↦ ¬H.Adj v w
  let parts : Finset (Finset V) := univ.image cls
  have hcls_self : ∀ v : V, v ∈ cls v := fun v ↦ mem_filter.mpr ⟨mem_univ _, H.loopless.irrefl v⟩
  have hcls_eq : ∀ u v : V, ¬H.Adj u v → cls u = cls v := fun u v huv ↦ by
    ext w
    simp only [cls, mem_filter, mem_univ, true_and]
    exact ⟨fun huw ↦ htrans v u w (fun h ↦ huv h.symm) huw, fun hvw ↦ htrans u v w huv hvw⟩
  have hcls_disj : ∀ C₁ ∈ parts, ∀ C₂ ∈ parts, C₁ ≠ C₂ → Disjoint C₁ C₂ := by
    intro C₁ h1 C₂ h2 hne
    obtain ⟨u, _, rfl⟩ := mem_image.mp h1
    obtain ⟨v, _, rfl⟩ := mem_image.mp h2
    rw [disjoint_left]
    intro w hw1 hw2
    have huv : ¬H.Adj u v :=
      htrans u w v (mem_filter.mp hw1).2 (fun h ↦ (mem_filter.mp hw2).2 h.symm)
    exact hne (hcls_eq u v huv)
  have hparts_le : #parts ≤ r := by
    by_contra hgt
    have hge : r + 1 ≤ #parts := by omega
    obtain ⟨Q, hQsub, hQcard⟩ := exists_subset_card_eq hge
    have hnonempty : ∀ C ∈ Q, C.Nonempty := fun C hC ↦ by
      obtain ⟨v, _, rfl⟩ := mem_image.mp (hQsub hC)
      exact ⟨v, hcls_self v⟩
    let pick (C : Finset V) : V := if h : C.Nonempty then h.choose else
      (Classical.choice (by
        obtain ⟨C₀, hC₀⟩ := card_pos.mp (by omega : 0 < #Q)
        exact ⟨(hnonempty C₀ hC₀).choose⟩))
    have hpickMem : ∀ C ∈ Q, pick C ∈ C := fun C hC ↦ by
      simp only [pick, hnonempty C hC, ↓reduceDIte]
      exact (hnonempty C hC).choose_spec
    have hpickInj : Set.InjOn pick (Q : Set (Finset V)) := by
      intro C₁ h1 C₂ h2 heq
      by_contra hne
      have hd := hcls_disj C₁ (hQsub h1) C₂ (hQsub h2) hne
      exact disjoint_left.mp hd (hpickMem C₁ h1) (heq ▸ hpickMem C₂ h2)
    let K : Finset V := Q.image pick
    refine hHfree K ⟨?_, by rw [card_image_of_injOn hpickInj, hQcard]⟩
    intro a ha b hb hab
    obtain ⟨C₁, hC₁, rfl⟩ := mem_image.mp ha
    obtain ⟨C₂, hC₂, rfl⟩ := mem_image.mp hb
    have hCne : C₁ ≠ C₂ := fun h ↦ hab (by rw [h])
    by_contra hnadj
    obtain ⟨u, _, hC₁eq⟩ := mem_image.mp (hQsub hC₁)
    obtain ⟨v, _, hC₂eq⟩ := mem_image.mp (hQsub hC₂)
    have hmem1 : pick C₁ ∈ cls u := hC₁eq ▸ hpickMem C₁ hC₁
    have hmem2 : pick C₂ ∈ cls v := hC₂eq ▸ hpickMem C₂ hC₂
    have h1 : ¬H.Adj u (pick C₁) := (mem_filter.mp hmem1).2
    have h2 : ¬H.Adj v (pick C₂) := (mem_filter.mp hmem2).2
    have huv : ¬H.Adj u v := htrans u (pick C₂) v (htrans u (pick C₁) (pick C₂) h1 hnadj)
      (fun h ↦ h2 h.symm)
    exact hCne (hC₁eq.symm.trans ((hcls_eq u v huv).trans hC₂eq))
  -- Step 4: Bound `numCliques H r` by `((Fintype.card V : ℝ) / r)^r`.
  have hHbound : (numCliques H r : ℝ) ≤ ((Fintype.card V : ℝ) / (r : ℝ)) ^ r := by
    by_cases hlt : #parts < r
    · -- Pigeonhole: no `r`-clique exists!
      have hzero : numCliques H r = 0 := by
        rw [numCliques, card_eq_zero, filter_eq_empty_iff]
        intro S _ hS
        have hltCard : #(S.image cls) < #S := by
          calc #(S.image cls) ≤ #parts := card_le_card (image_subset_image (subset_univ S))
            _ < r := hlt
            _ = #S := hS.2.symm
        obtain ⟨a, ha, b, hb, hab, heq⟩ := exists_ne_map_eq_of_card_lt_of_maps_to
          (s := S) (t := S.image cls) (f := cls) hltCard (fun x hx ↦ mem_image_of_mem cls hx)
        have hbIn : b ∈ cls a := heq ▸ hcls_self b
        exact (mem_filter.mp hbIn).2 (hS.1 ha hb hab)
      rw [hzero, Nat.cast_zero]
      positivity
    · -- `#parts = r`: every `r`-clique picks one vertex from each part, so `#cliques ≤ ∏ #C`.
      have hcardEq : #parts = r := le_antisymm hparts_le (not_lt.mp hlt)
      have hsumCard : ∑ C ∈ parts, #C = Fintype.card V := by
        rw [← card_biUnion (fun C₁ h1 C₂ h2 hne ↦ hcls_disj C₁ h1 C₂ h2 hne)]
        congr 1
        ext v
        simp only [mem_biUnion, mem_univ, iff_true]
        exact ⟨cls v, mem_image_of_mem cls (mem_univ v), hcls_self v⟩
      -- Map each `r`-clique `S` injectively to the choice function `C ↦ unique element of S ∩ C`.
      have hprodBound : numCliques H r ≤ ∏ C ∈ parts, #C := by
        rw [numCliques]
        have hFintype : Fintype.card (∀ C : parts, C.1) = ∏ C ∈ parts, #C := by
          rw [Fintype.card_pi]
          simp only [Fintype.card_coe]
          exact Finset.prod_attach parts (fun C ↦ #C)
        rw [← hFintype]
        have huniq : ∀ S : Finset V, H.IsNClique r S → ∀ C ∈ parts, ∃! v, v ∈ S ∧ v ∈ C := by
          intro S hS C hC
          have hinj : Set.InjOn cls (S : Set V) := by
            intro a ha b hb heq
            by_contra hab
            have hbIn : b ∈ cls a := heq ▸ hcls_self b
            exact (mem_filter.mp hbIn).2 (hS.1 ha hb hab)
          have himg : S.image cls = parts := eq_of_subset_of_card_le
            (image_subset_image (subset_univ S))
            (by rw [card_image_of_injOn hinj, hS.2, hcardEq])
          obtain ⟨v, hvS, hvC⟩ := mem_image.mp (himg.symm ▸ hC)
          refine ⟨v, ⟨hvS, hvC ▸ hcls_self v⟩, fun w ⟨hwS, hwC⟩ ↦ ?_⟩
          by_contra hne
          have hwIn : w ∈ cls v := hvC ▸ hwC
          have h1 : ¬H.Adj v w := (mem_filter.mp hwIn).2
          exact h1 (hS.1 hvS hwS (Ne.symm hne))
        let f : {S : Finset V // H.IsNClique r S} → (∀ C : parts, C.1) := fun S C ↦
          ⟨(huniq S.1 S.2 C.1 C.2).choose, (huniq S.1 S.2 C.1 C.2).choose_spec.1.2⟩
        have hfInj : Function.Injective f := by
          intro S₁ S₂ heq
          apply Subtype.ext
          ext v
          let C : parts := ⟨cls v, mem_image_of_mem cls (mem_univ v)⟩
          have hCeq : (f S₁ C).1 = (f S₂ C).1 := congrArg Subtype.val (congrFun heq C)
          constructor
          · intro hv1
            have h1 : v = (f S₁ C).1 :=
              (huniq S₁.1 S₁.2 C.1 C.2).choose_spec.2 v ⟨hv1, hcls_self v⟩
            have h2 : (f S₂ C).1 ∈ S₂.1 := (huniq S₂.1 S₂.2 C.1 C.2).choose_spec.1.1
            exact (h1.trans hCeq).symm ▸ h2
          · intro hv2
            have h2 : v = (f S₂ C).1 :=
              (huniq S₂.1 S₂.2 C.1 C.2).choose_spec.2 v ⟨hv2, hcls_self v⟩
            have h1 : (f S₁ C).1 ∈ S₁.1 := (huniq S₁.1 S₁.2 C.1 C.2).choose_spec.1.1
            exact (h2.trans hCeq.symm).symm ▸ h1
        have hle := Fintype.card_le_of_injective f hfInj
        simpa [Fintype.card_subtype] using hle
      -- Apply AM-GM: `(∏ C ∈ parts, #C) ≤ ((∑ C ∈ parts, #C) / r) ^ r`.
      have hrPos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr
      have hamgm := Real.geom_mean_le_arith_mean_weighted parts
        (fun _ ↦ 1 / (r : ℝ)) (fun C ↦ (#C : ℝ))
        (fun _ _ ↦ by positivity)
        (by rw [sum_const, nsmul_eq_mul, hcardEq]; field_simp)
        (fun _ _ ↦ Nat.cast_nonneg _)
      have hprodR : (∏ C ∈ parts, (#C : ℝ) ^ (1 / (r : ℝ))) ^ r = ∏ C ∈ parts, (#C : ℝ) := by
        rw [← Finset.prod_pow]
        refine Finset.prod_congr rfl fun C _ ↦ ?_
        rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _)]
        have : (1 / (r : ℝ)) * (r : ℝ) = 1 := by field_simp
        rw [this, Real.rpow_one]
      have hsumR : ∑ C ∈ parts, 1 / (r : ℝ) * (#C : ℝ) = (Fintype.card V : ℝ) / (r : ℝ) := by
        rw [← mul_sum, show ∑ C ∈ parts, (#C : ℝ) =
          (Fintype.card V : ℝ) from by exact_mod_cast hsumCard]
        ring
      rw [hsumR] at hamgm
      have hpow := pow_le_pow_left₀
        (Finset.prod_nonneg fun _ _ ↦ Real.rpow_nonneg (Nat.cast_nonneg _) _) hamgm r
      rw [hprodR] at hpow
      have hcast : (numCliques H r : ℝ) ≤ ∏ C ∈ parts, (#C : ℝ) := by exact_mod_cast hprodBound
      exact hcast.trans hpow
  have hGcast : (#(univ.filter fun S : Finset V ↦ G.IsNClique r S) : ℝ) ≤ (numCliques H r : ℝ) := by
    have hEq : #{S : Finset V | G.IsNClique r S} = numCliques G r := by
      rw [numCliques]; congr 1; ext S; simp
    exact_mod_cast hEq.trans_le hGleH
  exact hGcast.trans hHbound

/-- Numerical bound: for `n ≥ 2` and `m ≤ n`, `(m / (n / 2))^(n / 2) ≤ 2 * 2^(n / 2 : ℝ)`. -/
private theorem div_half_pow_le_two_mul_rpow {n m : ℕ} (hn : 2 ≤ n) (hmn : m ≤ n) :
    ((m : ℝ) / ((n / 2 : ℕ) : ℝ)) ^ (n / 2) ≤ 2 * (2 : ℝ) ^ ((n : ℝ) / 2) := by
  set r : ℕ := n / 2
  have hr1 : 1 ≤ r := by omega
  have hrPos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr1
  have hnle : n ≤ 2 * r + 1 := by omega
  have h1 : (m : ℝ) / (r : ℝ) ≤ 2 * (1 + 1 / (2 * (r : ℝ))) := by
    rw [div_le_iff₀ hrPos]
    have h2 : (m : ℝ) ≤ 2 * (r : ℝ) + 1 := by exact_mod_cast (hmn.trans hnle)
    have h3 : 2 * (1 + 1 / (2 * (r : ℝ))) * (r : ℝ) = 2 * (r : ℝ) + 1 := by field_simp
    linarith
  have h2 : ((m : ℝ) / (r : ℝ)) ^ r ≤ (2 : ℝ) ^ r * (1 + 1 / (2 * (r : ℝ))) ^ r := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity) h1 r
  have h3 : (1 + 1 / (2 * (r : ℝ))) ^ r ≤ Real.exp (1 / 2) := by
    calc (1 + 1 / (2 * (r : ℝ))) ^ r
        ≤ (Real.exp (1 / (2 * (r : ℝ)))) ^ r :=
          pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (1 / (2 * (r : ℝ)))]) r
      _ = Real.exp ((r : ℝ) * (1 / (2 * (r : ℝ)))) := (Real.exp_nat_mul _ r).symm
      _ = Real.exp (1 / 2) := by congr 1; field_simp
  have hexpLt2 : Real.exp (1 / 2 : ℝ) ≤ 2 := by
    have hsq : Real.exp (1 / 2 : ℝ) * Real.exp (1 / 2 : ℝ) ≤ 2 * 2 := by
      rw [← Real.exp_add]
      norm_num
      linarith [Real.exp_one_lt_d9]
    nlinarith [Real.exp_pos (1 / 2 : ℝ)]
  have h2pow : (2 : ℝ) ^ r ≤ (2 : ℝ) ^ ((n : ℝ) / 2) := by
    rw [← Real.rpow_natCast]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    have : 2 * r ≤ n := by omega
    have hR : (2 : ℝ) * (r : ℝ) ≤ (n : ℝ) := by exact_mod_cast this
    linarith
  calc ((m : ℝ) / (r : ℝ)) ^ r
      ≤ (2 : ℝ) ^ r * (1 + 1 / (2 * (r : ℝ))) ^ r := h2
    _ ≤ (2 : ℝ) ^ r * Real.exp (1 / 2) := mul_le_mul_of_nonneg_left h3 (by positivity)
    _ ≤ (2 : ℝ) ^ r * 2 := mul_le_mul_of_nonneg_left hexpLt2 (by positivity)
    _ ≤ (2 : ℝ) ^ ((n : ℝ) / 2) * 2 := mul_le_mul_of_nonneg_right h2pow (by norm_num)
    _ = 2 * (2 : ℝ) ^ ((n : ℝ) / 2) := mul_comm _ _

end Zykov

/-! ### Proposition `prop:monotonemaj`: Depth-3 monotone bottom fan-in 2 circuits for `MAJ_n` -/

/-- `monotoneTwoCnfClass n` is admissible for `majority n` whenever `n ≥ 1`. -/
private theorem admissible_monotoneTwoCnf_majority {n : ℕ} (hn : 1 ≤ n) :
    (monotoneTwoCnfClass n).Admissible (majority n) := by
  classical
  have hpos := minMonotoneDepthThreeSize_majority_pos hn
  obtain ⟨⟨x, hx⟩, ⟨y, hy⟩⟩ := (minMonotoneDepthThreeSize_pos_iff monotone_majority).mp hpos
  refine ⟨⟨x, mem_ones.mpr hx⟩, ?_, ?_⟩
  · intro φ hφ _
    by_contra hle
    have hnil : φ = [] :=
      List.eq_nil_of_length_eq_zero (by simpa [monotoneTwoCnfClass_size] using hle)
    have hfy : majority n y = true := hφ.2 y (by simp [monotoneTwoCnfClass_eval, hnil])
    exact Bool.noConfusion (hfy.symm.trans hy)
  · -- Express `majority n` as the OR of unit-clause monotone CNFs over all `⌈n/2⌉`-subsets.
    set τ := (n + 1) / 2
    let termCNF (S : Finset (Fin n)) : CNF (Fin n) := S.toList.map fun v ↦ [(v, true)]
    let F : List (CNF (Fin n)) := (powersetCard τ (univ : Finset (Fin n))).toList.map termCNF
    refine ⟨F, ?_, fun z ↦ ?_⟩
    · intro φ hφ
      obtain ⟨S, _, rfl⟩ := List.mem_map.mp hφ
      refine ⟨isMonotoneCNF_iff.mpr fun c hc ↦ ?_, fun c hc ↦ ?_⟩
      · obtain ⟨v, _, rfl⟩ := List.mem_map.mp hc
        refine isMonotoneClause_iff.mpr fun l hl ↦ ?_
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
        exact hl ▸ rfl
      · obtain ⟨v, _, rfl⟩ := List.mem_map.mp hc
        simp
    · rw [Bool.eq_iff_iff, List.any_eq_true, majority_eq_true_iff]
      simp only [F, List.mem_map, mem_toList, mem_powersetCard, subset_univ, true_and,
        monotoneTwoCnfClass_eval]
      constructor
      · rintro ⟨_, ⟨S, hSc, rfl⟩, hSz⟩
        have hsub : S ⊆ univ.filter fun i ↦ z i = true := by
          intro v hv
          have hc : [(v, true)] ∈ termCNF S := List.mem_map.mpr ⟨v, mem_toList.mpr hv, rfl⟩
          have hev := (CNF.eval_eq_true_iff z _).mp hSz _ hc
          simpa [Clause.eval_eq_true_iff] using hev
        exact hSc.symm.trans_le (card_le_card hsub)
      · intro hw
        obtain ⟨S, hSsub, hSc⟩ := exists_subset_card_eq hw
        refine ⟨termCNF S, ⟨S, hSc, rfl⟩, (CNF.eval_eq_true_iff z _).mpr fun c hc ↦ ?_⟩
        obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hc
        have hzv : z v = true := (mem_filter.mp (hSsub (mem_toList.mp hv))).2
        simp [hzv]

/-- Upper bound on the number of middle-slice solutions of any monotone 2-CNF `φ ≤ MAJ_n`. -/
private theorem card_middleSlice_monotoneTwoCnf_le {n : ℕ} (hn : 2 ≤ n)
    {φ : CNF (Fin n)} (hφ : φ ∈ (monotoneTwoCnfClass n).valid (majority n)) :
    (#((weightLayer n ((n + 1) / 2)).filter fun x ↦ φ.eval x = true) : ℝ) ≤
      2 * (2 : ℝ) ^ ((n : ℝ) / 2) := by
  classical
  by_cases hemp : [] ∈ φ
  · have hzero : ∀ x : BitString n, φ.eval x = false := fun x ↦ by
      rw [← Bool.not_eq_true, CNF.eval_eq_true_iff]
      intro h; exact Bool.false_ne_true (h [] hemp)
    rw [filter_eq_empty_iff.mpr fun x _ ↦ by simp [hzero], card_empty, Nat.cast_zero]
    positivity
  have hposLit : ∀ c ∈ φ, ∀ l ∈ c, l.2 = true := fun c hc l hl ↦
    isMonotoneClause_iff.mp (isMonotoneCNF_iff.mp hφ.1.1 c hc) l hl
  -- Variables forced by 1-variable clauses (`c` has all literals on the same variable `v`).
  let U : Finset (Fin n) := univ.filter fun v ↦
    ∃ c ∈ φ, c ≠ [] ∧ ∀ l ∈ c, l.1 = v
  let V' := {v : Fin n // v ∉ U}
  -- Graph `G` on `V'` whose edges are the 2-variable clauses wholly inside `V'`.
  let G : SimpleGraph V' := {
    Adj := fun u v ↦ u ≠ v ∧ ∃ c ∈ φ, ∀ l ∈ c, l.1 = u.1 ∨ l.1 = v.1
    symm := ⟨fun u v ⟨hne, c, hc, hvars⟩ ↦
      ⟨hne.symm, c, hc, fun l hl ↦ (hvars l hl).symm⟩⟩
    loopless := ⟨fun _ h ↦ h.1 rfl⟩
  }
  -- Every `c ∈ φ` either touches `U` or is an edge of `G`!
  have hclause : ∀ c ∈ φ, (∃ v ∈ U, (v, true) ∈ c) ∨
      ∃ u v : V', G.Adj u v ∧ ∀ l ∈ c, l.1 = u.1 ∨ l.1 = v.1 := by
    intro c hc
    have hcne : c ≠ [] := fun h ↦ hemp (h ▸ hc)
    have hclen : c.length ≤ 2 := hφ.1.2 c hc
    rcases c with _ | ⟨l₁, _ | ⟨l₂, _ | _⟩⟩
    · exact (hcne rfl).elim
    · left
      have hp1 : l₁.2 = true := hposLit [l₁] hc l₁ List.mem_cons_self
      refine ⟨l₁.1, mem_filter.mpr ⟨mem_univ _, [l₁], hc, by simp, fun l hl ↦ ?_⟩, ?_⟩
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hl; rw [hl]
      · exact hp1 ▸ List.mem_cons_self
    · by_cases heq : l₁.1 = l₂.1
      · left
        have hp1 : l₁.2 = true := hposLit [l₁, l₂] hc l₁ List.mem_cons_self
        refine ⟨l₁.1, mem_filter.mpr ⟨mem_univ _, [l₁, l₂], hc, by simp, fun l hl ↦ ?_⟩, ?_⟩
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
          rcases hl with rfl | rfl
          · rfl
          · exact heq.symm
        · exact hp1 ▸ List.mem_cons_self
      · by_cases hu1 : l₁.1 ∈ U
        · left
          have hp1 : l₁.2 = true := hposLit [l₁, l₂] hc l₁ List.mem_cons_self
          exact ⟨l₁.1, hu1, hp1 ▸ List.mem_cons_self⟩
        · by_cases hu2 : l₂.1 ∈ U
          · left
            have hp2 : l₂.2 = true :=
              hposLit [l₁, l₂] hc l₂ (List.mem_cons_of_mem _ List.mem_cons_self)
            exact ⟨l₂.1, hu2, hp2 ▸ List.mem_cons_of_mem _ List.mem_cons_self⟩
          · right
            refine ⟨⟨l₁.1, hu1⟩, ⟨l₂.1, hu2⟩, ⟨fun h ↦ heq (congrArg Subtype.val h), [l₁, l₂], hc,
              fun l hl ↦ ?_⟩, fun l hl ↦ ?_⟩
            · simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
              rcases hl with rfl | rfl <;> simp
            · simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
              rcases hl with rfl | rfl <;> simp
    · simp at hclen
  -- Claim 1: `Gᶜ` is `K_{n/2 + 1}`-free!
  have hfree : Gᶜ.CliqueFree (n / 2 + 1) := by
    intro K hK
    let x : BitString n := fun i ↦ decide (∀ hi : i ∉ U, (⟨i, hi⟩ : V') ∉ K)
    have hφx : φ.eval x = true := by
      rw [CNF.eval_eq_true_iff]
      intro c hc
      rcases hclause c hc with ⟨v, hvU, hvc⟩ | ⟨u, v, hadj, hvars⟩
      · refine (Clause.eval_eq_true_iff x c).mpr ⟨(v, true), hvc, ?_⟩
        simp [x, hvU]
      · -- At least one of `u, v` is not in `K` since `G.Adj u v` and `K` is a clique of `Gᶜ`.
        have hnotBoth : ¬(u ∈ K ∧ v ∈ K) := by
          rintro ⟨huK, hvK⟩
          have := hK.1 huK hvK hadj.1
          exact this.2 hadj
        have hEx : u ∉ K ∨ v ∉ K := by tauto
        have hcne : c ≠ [] := fun h ↦ hemp (h ▸ hc)
        -- Actually check if `u.1` or `v.1` actually appears in `c`:
        by_cases huIn : (u.1, true) ∈ c
        · by_cases hvIn : (v.1, true) ∈ c
          · rcases hEx with huNot | hvNot
            · refine (Clause.eval_eq_true_iff x c).mpr ⟨(u.1, true), huIn, ?_⟩
              simp [x, u.2, huNot]
            · refine (Clause.eval_eq_true_iff x c).mpr ⟨(v.1, true), hvIn, ?_⟩
              simp [x, v.2, hvNot]
          · -- All literals of `c` must have variable `u.1`, contradicting `u.2 : u.1 ∉ U`!
            exfalso
            apply u.2
            refine mem_filter.mpr ⟨mem_univ _, c, hc, hcne, fun l hl ↦ ?_⟩
            rcases hvars l hl with h | h
            · exact h
            · exfalso
              have hpos : l.2 = true := hposLit c hc l hl
              have hlEq : l = (v.1, true) := Prod.ext h hpos
              exact hvIn (hlEq ▸ hl)
        · exfalso
          apply v.2
          refine mem_filter.mpr ⟨mem_univ _, c, hc, hcne, fun l hl ↦ ?_⟩
          rcases hvars l hl with h | h
          · exfalso
            have hpos : l.2 = true := hposLit c hc l hl
            have hlEq : l = (u.1, true) := Prod.ext h hpos
            exact huIn (hlEq ▸ hl)
          · exact h
    have hmaj : majority n x = true := hφ.2 x hφx
    have hw : (n + 1) / 2 ≤ weight x := majority_eq_true_iff.mp hmaj
    -- Count false coordinates of `x`: they are precisely `K.map Subtype.val`, of size `n / 2 + 1`.
    have hfalse : #{i : Fin n | x i = false} = n / 2 + 1 := by
      rw [← hK.2]
      refine (card_nbij Subtype.val ?_ ?_ ?_).symm
      · intro v hv
        have hv' : v ∈ K := hv
        refine mem_filter.mpr ⟨mem_univ _, ?_⟩
        simp [x, v.2, hv']
      · intro _ _ _ _ h
        exact Subtype.ext h
      · intro i hi
        have hxi : x i = false := (mem_filter.mp hi).2
        simp only [x, decide_eq_false_iff_not, not_forall, not_not] at hxi
        obtain ⟨hiU, hiK⟩ := hxi
        exact ⟨⟨i, hiU⟩, hiK, rfl⟩
    have hsum : #{i : Fin n | x i = false} = n - weight x := by
      simpa using card_filter_eq_false_eq_card_sub_weight x
    omega
  -- Claim 2: Each `x ∈ weightLayer n ((n + 1) / 2)` with `φ.eval x = true` maps injectively to an
  -- `(n / 2)`-clique of `Gᶜ` via `x ↦ {v : V' | x v.1 = false}`.
  have hcardLe : #((weightLayer n ((n + 1) / 2)).filter fun x ↦ φ.eval x = true) ≤
      #(univ.filter fun K : Finset V' ↦ Gᶜ.IsNClique (n / 2) K) := by
    refine card_le_card_of_injOn (fun x ↦ univ.filter fun v : V' ↦ x v.1 = false) ?_ ?_
    · intro x hx
      obtain ⟨hxw, hφx⟩ := mem_filter.mp hx
      have hUtrue : ∀ v ∈ U, x v = true := by
        intro v hv
        obtain ⟨c, hc, _, hvars⟩ := (mem_filter.mp hv).2
        obtain ⟨l, hl, hlx⟩ := (Clause.eval_eq_true_iff x c).mp
          ((CNF.eval_eq_true_iff x φ).mp hφx c hc)
        have hpos : l.2 = true := hposLit c hc l hl
        rw [← hvars l hl, hlx, hpos]
      refine mem_filter.mpr ⟨mem_univ _, ?_, ?_⟩
      · intro u hu v hv huv
        refine ⟨huv, fun hadj ↦ ?_⟩
        obtain ⟨_, c, hc, hvars⟩ := hadj
        obtain ⟨l, hl, hlx⟩ := (Clause.eval_eq_true_iff x c).mp
          ((CNF.eval_eq_true_iff x φ).mp hφx c hc)
        have hpos : l.2 = true := hposLit c hc l hl
        rcases hvars l hl with h1 | h2
        · have huF : x u.1 = false := (mem_filter.mp hu).2
          rw [h1, huF] at hlx
          exact Bool.false_ne_true (hlx.trans hpos)
        · have hvF : x v.1 = false := (mem_filter.mp hv).2
          rw [h2, hvF] at hlx
          exact Bool.false_ne_true (hlx.trans hpos)
      · have hbi : #(univ.filter fun v : V' ↦ x v.1 = false) = #{i : Fin n | x i = false} := by
          refine card_nbij Subtype.val ?_ ?_ ?_
          · intro v hv; exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hv).2⟩
          · intro _ _ _ _ h; exact Subtype.ext h
          · intro i hi
            have hxi : x i = false := (mem_filter.mp hi).2
            have hiU : i ∉ U := fun h ↦ Bool.noConfusion ((hUtrue i h).symm.trans hxi)
            exact ⟨⟨i, hiU⟩, mem_filter.mpr ⟨mem_univ _, hxi⟩, rfl⟩
        rw [hbi, card_filter_eq_false_eq_card_sub_weight, Fintype.card_fin,
          mem_weightLayer.mp hxw]
        omega
    · intro x₁ hx₁ x₂ hx₂ heq
      have hUtrue (x : BitString n) (hφx : φ.eval x = true) : ∀ v ∈ U, x v = true := by
        intro v hv
        obtain ⟨c, hc, _, hvars⟩ := (mem_filter.mp hv).2
        obtain ⟨l, hl, hlx⟩ := (Clause.eval_eq_true_iff x c).mp
          ((CNF.eval_eq_true_iff x φ).mp hφx c hc)
        rw [← hvars l hl, hlx, hposLit c hc l hl]
      funext i
      by_cases hiU : i ∈ U
      · rw [hUtrue x₁ (mem_filter.mp hx₁).2 i hiU, hUtrue x₂ (mem_filter.mp hx₂).2 i hiU]
      · dsimp only at heq
        have hmem : (⟨i, hiU⟩ : V') ∈ (univ.filter fun v : V' ↦ x₁ v.1 = false) ↔
            (⟨i, hiU⟩ : V') ∈ (univ.filter fun v : V' ↦ x₂ v.1 = false) := by rw [heq]
        simp only [mem_filter, mem_univ, true_and] at hmem
        cases h1 : x₁ i <;> cases h2 : x₂ i <;> simp_all
  -- Claim 3: Apply Zykov's theorem to `Gᶜ` on `V'` (`Fintype.card V' ≤ n`)!
  have hZykov := card_isNClique_le_div_pow_of_cliqueFree (G := Gᶜ) (r := n / 2) (by omega) hfree
  have hVle : Fintype.card V' ≤ n :=
    (Fintype.card_subtype_le fun v : Fin n ↦ v ∉ U).trans_eq (Fintype.card_fin n)
  have hcast : (#((weightLayer n ((n + 1) / 2)).filter fun x ↦ φ.eval x = true) : ℝ) ≤
      (#(univ.filter fun K : Finset V' ↦ Gᶜ.IsNClique (n / 2) K) : ℝ) := by
    exact_mod_cast hcardLe
  exact hcast.trans (hZykov.trans (div_half_pow_le_two_mul_rpow hn hVle))

/-- Lower bound on `(monotoneTwoCnfClass n).maxOneSidedCorr (majority n)` via a disjoint matching
of `⌊n/2⌋` edges (plus a singleton clause if `n` is odd). -/
private theorem matching_lower_bound_corr {n : ℕ} (hn : 2 ≤ n) :
    (2 : ℝ) ^ (n / 2) / (((n + 1) / 2 : ℝ) * (n.choose ((n + 1) / 2) : ℝ)) ≤
      (monotoneTwoCnfClass n).maxOneSidedCorr (majority n) := by
  classical
  have hn1 : 1 ≤ n := by omega
  have hadm := admissible_monotoneTwoCnf_majority hn1
  rw [hardest_dist_majority_of_monotone_relabel hn1 hadm (fun _ ↦ rfl) (fun _ ↦ rfl)
    (fun _ h ↦ h.1) (fun σ φ h ↦ ⟨h.1.relabel σ, fun c hc ↦ by
      obtain ⟨c₀, hc₀, rfl⟩ := List.mem_map.mp hc
      simpa [Clause.length_relabel] using h.2 c₀ hc₀⟩)]
  set r : ℕ := n / 2
  let pairClauses : CNF (Fin n) :=
    (List.finRange r).map fun j : Fin r ↦
      [(⟨2 * j.val, by omega⟩, true), (⟨2 * j.val + 1, by omega⟩, true)]
  let φ₀ : CNF (Fin n) :=
    if hodd : n % 2 = 1 then [(⟨n - 1, by omega⟩, true)] :: pairClauses else pairClauses
  have hφ₀mem : φ₀ ∈ (monotoneTwoCnfClass n).mem := by
    have hpair : IsMonotoneCNF pairClauses ∧ ∀ c ∈ pairClauses, c.length ≤ 2 := by
      refine ⟨isMonotoneCNF_iff.mpr fun c hc ↦ ?_, fun c hc ↦ ?_⟩
      · obtain ⟨j, _, rfl⟩ := List.mem_map.mp hc
        refine isMonotoneClause_iff.mpr fun l hl ↦ ?_
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
        rcases hl with rfl | rfl <;> rfl
      · obtain ⟨j, _, rfl⟩ := List.mem_map.mp hc; simp
    dsimp only [φ₀]
    split_ifs with hodd
    · refine ⟨isMonotoneCNF_cons.mpr ⟨isMonotoneClause_iff.mpr fun l hl ↦ ?_, hpair.1⟩,
        fun c hc ↦ ?_⟩
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
        exact hl ▸ rfl
      · rcases List.mem_cons.mp hc with rfl | hc'
        · simp
        · exact hpair.2 c hc'
    · exact hpair
  have hφ₀sub : OneSidedSub (fun x ↦ φ₀.eval x) (majority n) := by
    intro x hx
    rw [majority_eq_true_iff]
    -- Each pair `(2j, 2j+1)` contributes at least 1 true bit, and `n - 1` contributes 1 if `n` odd.
    have hpairTrue : ∀ j : Fin r, x ⟨2 * j.val, by omega⟩ = true ∨
        x ⟨2 * j.val + 1, by omega⟩ = true := by
      intro j
      have hmem : [(⟨2 * j.val, by omega⟩, true), (⟨2 * j.val + 1, by omega⟩, true)] ∈ φ₀ := by
        have hp : [(⟨2 * j.val, by omega⟩, true), (⟨2 * j.val +
          1, by omega⟩, true)] ∈ pairClauses :=
          List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩
        dsimp only [φ₀]
        split_ifs
        · exact List.mem_cons_of_mem _ hp
        · exact hp
      have hev := (CNF.eval_eq_true_iff x φ₀).mp hx _ hmem
      simpa [Clause.eval_eq_true_iff] using hev
    let pick (j : Fin r) : Fin n :=
      if x ⟨2 * j.val, by omega⟩ = true then ⟨2 * j.val, by omega⟩ else ⟨2 * j.val + 1, by omega⟩
    have hpickTrue : ∀ j : Fin r, x (pick j) = true := fun j ↦ by
      dsimp only [pick]
      split_ifs with h
      · exact h
      · exact (hpairTrue j).resolve_left h
    have hpickInj : Function.Injective pick := by
      intro j₁ j₂ heq
      have hval : (pick j₁).val = (pick j₂).val := congrArg Fin.val heq
      dsimp only [pick] at hval
      split_ifs at hval <;> simp only at hval <;> (apply Fin.ext; omega)
    by_cases hodd : n % 2 = 1
    · have hlast : x ⟨n - 1, by omega⟩ = true := by
        have hmem : [(⟨n - 1, by omega⟩, true)] ∈ φ₀ := by simp [φ₀, hodd]
        simpa [Clause.eval_eq_true_iff] using (CNF.eval_eq_true_iff x φ₀).mp hx _ hmem
      have hnotMem : (⟨n - 1, by omega⟩ : Fin n) ∉ univ.image pick := by
        intro hm
        obtain ⟨j, _, hj⟩ := mem_image.mp hm
        have hval := congrArg Fin.val hj
        dsimp only [pick] at hval
        split_ifs at hval <;> simp only at hval <;> omega
      have hsub : insert (⟨n - 1, by omega⟩ : Fin n) (univ.image pick) ⊆
          univ.filter fun i ↦ x i = true := by
        intro i hi
        rcases mem_insert.mp hi with rfl | hi'
        · exact mem_filter.mpr ⟨mem_univ _, hlast⟩
        · obtain ⟨j, _, rfl⟩ := mem_image.mp hi'
          exact mem_filter.mpr ⟨mem_univ _, hpickTrue j⟩
      have hcard := card_le_card hsub
      rw [card_insert_of_notMem hnotMem, card_image_of_injective _ hpickInj, card_univ,
        Fintype.card_fin] at hcard
      change (n + 1) / 2 ≤ #{i | x i = true}
      omega
    · have hsub : univ.image pick ⊆ univ.filter fun i ↦ x i = true := by
        intro i hi
        obtain ⟨j, _, rfl⟩ := mem_image.mp hi
        exact mem_filter.mpr ⟨mem_univ _, hpickTrue j⟩
      have hcard := card_le_card hsub
      rw [card_image_of_injective _ hpickInj, card_univ, Fintype.card_fin] at hcard
      change (n + 1) / 2 ≤ #{i | x i = true}
      omega
  have hφ₀len : φ₀.length = (n + 1) / 2 := by
    dsimp only [φ₀, pairClauses]
    split_ifs with hodd <;> simp <;> omega
  -- Count middle-slice solutions of `φ₀`: at least `2^r` (by choosing 1 bit from each pair).
  let mkVec (b : Fin r → Bool) : BitString n := fun i ↦
    if h : i.val / 2 < r then
      if i.val % 2 = 0 then !b ⟨i.val / 2, h⟩ else b ⟨i.val / 2, h⟩
    else true
  have hmkInj : Function.Injective mkVec := by
    intro b₁ b₂ heq
    funext j
    have h1 := congrFun heq ⟨2 * j.val + 1, by omega⟩
    have hdiv : (2 * j.val + 1) / 2 = j.val := by omega
    have hlt : (2 * j.val + 1) / 2 < r := by omega
    have hmod : (2 * j.val + 1) % 2 = 1 := by omega
    simpa [mkVec, hlt, hmod, hdiv] using h1
  have hmkMem : ∀ b : Fin r → Bool,
      mkVec b ∈ (weightLayer n ((n + 1) / 2)).filter fun x ↦ φ₀.eval x = true := by
    intro b
    refine mem_filter.mpr ⟨mem_weightLayer.mpr ?_, ?_⟩
    · -- Weight of `mkVec b` is `(n + 1) / 2`: exactly one of `2j, 2j+1` is true, plus `n-1` if odd.
      have hpairW : ∀ j : Fin r,
          (mkVec b ⟨2 * j.val, by omega⟩).toNat + (mkVec b ⟨2 * j.val + 1, by omega⟩).toNat =
            1 := by
        intro j
        have hd1 : (2 * j.val) / 2 = j.val := by omega
        have hd2 : (2 * j.val + 1) / 2 = j.val := by omega
        have hm1 : (2 * j.val) % 2 = 0 := by omega
        have hm2 : (2 * j.val + 1) % 2 = 1 := by omega
        have hlt1 : (2 * j.val) / 2 < r := by omega
        have hlt2 : (2 * j.val + 1) / 2 < r := by omega
        simp only [mkVec, hd1, hd2, hm1, hm2, j.isLt, ↓reduceDIte, ↓reduceIte, one_ne_zero,
          Fin.eta]
        cases b j <;> rfl
      rw [weight_eq_sum_toNat]
      by_cases hodd : n % 2 = 1
      · have hnEq : n = 2 * r + 1 := by omega
        -- Pair coordinates `0..2r-1` plus last coordinate `2r = n - 1`.
        have hsum : ∑ i : Fin n, (mkVec b i).toNat =
            (∑ j : Fin r, ((mkVec b ⟨2 * j.val, by omega⟩).toNat +
              (mkVec b ⟨2 * j.val + 1, by omega⟩).toNat)) +
            (mkVec b ⟨n - 1, by omega⟩).toNat := by
          have heq1 : ∑ i : Fin n, (mkVec b i).toNat =
              ∑ i ∈ univ.erase ⟨n - 1, by omega⟩, (mkVec b i).toNat +
              (mkVec b ⟨n - 1, by omega⟩).toNat :=
            (Finset.sum_erase_add _ _ (mem_univ _)).symm
          rw [heq1]
          congr 1
          have hpairSum : ∑ j : Fin r, ((mkVec b ⟨2 * j.val, by omega⟩).toNat +
              (mkVec b ⟨2 * j.val + 1, by omega⟩).toNat) =
              ∑ p : Fin r × Fin 2, (mkVec b ⟨2 * p.1.val + p.2.val, by omega⟩).toNat := by
            rw [Fintype.sum_prod_type]
            refine sum_congr rfl fun j _ ↦ by simp [Fin.sum_univ_two]
          rw [hpairSum]
          refine (sum_nbij (fun p : Fin r × Fin 2 ↦ (⟨2 * p.1.val + p.2.val, by omega⟩ : Fin n))
            ?_ ?_ ?_ ?_).symm
          · intro p _
            refine mem_erase.mpr ⟨fun h ↦ ?_, mem_univ _⟩
            have hv := congrArg Fin.val h; simp only at hv; omega
          · intro p₁ _ p₂ _ h
            have hv := congrArg Fin.val h; simp only at hv
            exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
          · intro i hi
            have hne : i.val ≠ n - 1 := fun h ↦ (mem_erase.mp hi).1 (Fin.ext h)
            exact ⟨(⟨i.val / 2, by omega⟩, ⟨i.val % 2, Nat.mod_lt _ (by norm_num)⟩), mem_univ _,
              Fin.ext (by dsimp only; omega)⟩
          · intro _ _; rfl
        have hlast : (mkVec b ⟨n - 1, by omega⟩).toNat = 1 := by
          have hnlt : ¬((n - 1) / 2 < r) := by omega
          simp [mkVec, hnlt]
        rw [hsum, sum_congr rfl (fun j _ ↦ hpairW j), sum_const, card_univ, Fintype.card_fin,
          smul_eq_mul, mul_one, hlast]
        omega
      · have hsum : ∑ i : Fin n, (mkVec b i).toNat =
            ∑ j : Fin r, ((mkVec b ⟨2 * j.val, by omega⟩).toNat +
              (mkVec b ⟨2 * j.val + 1, by omega⟩).toNat) := by
          have hpairSum : ∑ j : Fin r, ((mkVec b ⟨2 * j.val, by omega⟩).toNat +
              (mkVec b ⟨2 * j.val + 1, by omega⟩).toNat) =
              ∑ p : Fin r × Fin 2, (mkVec b ⟨2 * p.1.val + p.2.val, by omega⟩).toNat := by
            rw [Fintype.sum_prod_type]
            refine sum_congr rfl fun j _ ↦ by simp [Fin.sum_univ_two]
          rw [hpairSum]
          refine (sum_nbij (fun p : Fin r × Fin 2 ↦ (⟨2 * p.1.val + p.2.val, by omega⟩ : Fin n))
            (fun _ _ ↦ mem_univ _) ?_ ?_ (fun _ _ ↦ rfl)).symm
          · intro p₁ _ p₂ _ h
            have hv := congrArg Fin.val h; simp only at hv
            exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
          · intro i _
            exact ⟨(⟨i.val / 2, by omega⟩, ⟨i.val % 2, Nat.mod_lt _ (by norm_num)⟩), mem_univ _,
              Fin.ext (by dsimp only; omega)⟩
        rw [hsum, sum_congr rfl (fun j _ ↦ hpairW j), sum_const, card_univ, Fintype.card_fin,
          smul_eq_mul, mul_one]
        omega
    · rw [CNF.eval_eq_true_iff]
      intro c hc
      have hpairSat : ∀ c ∈ pairClauses, c.eval (mkVec b) = true := by
        intro c hc
        obtain ⟨j, _, rfl⟩ := List.mem_map.mp hc
        rw [Clause.eval_eq_true_iff]
        have hd1 : (2 * j.val) / 2 = j.val := by omega
        have hd2 : (2 * j.val + 1) / 2 = j.val := by omega
        have hm1 : (2 * j.val) % 2 = 0 := by omega
        have hm2 : (2 * j.val + 1) % 2 = 1 := by omega
        cases hbj : b j
        · refine ⟨(⟨2 * j.val, by omega⟩, true), List.mem_cons_self, ?_⟩
          simp [mkVec, hm1, hd1, hbj]
        · refine ⟨(⟨2 * j.val + 1, by omega⟩, true), List.mem_cons_of_mem _ List.mem_cons_self, ?_⟩
          simp [mkVec, hm2, hd2, hbj]
      dsimp only [φ₀] at hc
      split_ifs at hc with hodd
      · rcases List.mem_cons.mp hc with rfl | hc'
        · rw [Clause.eval_eq_true_iff]
          refine ⟨(⟨n - 1, by omega⟩, true), List.mem_cons_self, ?_⟩
          have hnlt : ¬((n - 1) / 2 < r) := by omega
          simp [mkVec, hnlt]
        · exact hpairSat c hc'
      · exact hpairSat c hc
  have hcardGe : 2 ^ r ≤ #((weightLayer n ((n + 1) / 2)).filter fun x ↦ φ₀.eval x = true) := by
    have h1 := card_le_card_of_injOn (s := univ) mkVec (fun b _ ↦ hmkMem b) hmkInj.injOn
    simpa [Fintype.card_fun] using h1
  have hcorr := hadm.corrPerSize_le_corrAtDist (middleSliceDist hn1) ⟨hφ₀mem, hφ₀sub⟩
  rw [CircuitClass.corrPerSize_eq, monotoneTwoCnfClass_eval, monotoneTwoCnfClass_size,
    probEvent_middleSliceDist hn1, hφ₀len, div_div] at hcorr
  have hcast : (2 : ℝ) ^ r ≤
      (#((weightLayer n ((n + 1) / 2)).filter fun x ↦ φ₀.eval x = true) : ℝ) := by
    exact_mod_cast hcardGe
  have hdiv : (2 : ℝ) ^ r / (((n + 1) / 2 : ℝ) * (n.choose ((n + 1) / 2) : ℝ)) ≤
      (#((weightLayer n ((n + 1) / 2)).filter fun x ↦ φ₀.eval x = true) : ℝ) /
        ((n.choose ((n + 1) / 2) : ℝ) * (((n + 1) / 2 : ℕ) : ℝ)) := by
    have hchoosePos : (0 : ℝ) < (n.choose ((n + 1) / 2) : ℝ) :=
      Nat.cast_pos.mpr (Nat.choose_pos (by omega))
    have hmidLe : (((n + 1) / 2 : ℕ) : ℝ) ≤ ((n : ℝ) + 1) / 2 := by
      have : 2 * ((n + 1) / 2) ≤ n + 1 := by omega
      have hR : (2 : ℝ) * (((n + 1) / 2 : ℕ) : ℝ) ≤ (n : ℝ) + 1 := by exact_mod_cast this
      linarith
    have hmidPos : (0 : ℝ) < (((n + 1) / 2 : ℕ) : ℝ) := by
      exact_mod_cast (show 0 < (n + 1) / 2 by omega)
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have h1 : (2 : ℝ) ^ r * ((n.choose ((n + 1) / 2) : ℝ) * (((n + 1) / 2 : ℕ) : ℝ)) ≤
        (2 : ℝ) ^ r * ((n.choose ((n + 1) / 2) : ℝ) * (((n : ℝ) + 1) / 2)) := by
      gcongr
    have h2 : (2 : ℝ) ^ r * ((n.choose ((n + 1) / 2) : ℝ) * (((n : ℝ) + 1) / 2)) ≤
        (#((weightLayer n ((n + 1) / 2)).filter fun x ↦ φ₀.eval x = true) : ℝ) *
          (((n + 1) / 2 : ℝ) * (n.choose ((n + 1) / 2) : ℝ)) :=
      (mul_le_mul_of_nonneg_right hcast (by positivity)).trans_eq (by ring)
    linarith
  exact hdiv.trans hcorr

/-- Central binomial coefficient lower bound: `2^n / (n + 1) ≤ n.choose ((n + 1) / 2)`. -/
private theorem two_pow_div_le_choose_middle (n : ℕ) :
    (2 : ℝ) ^ n / ((n : ℝ) + 1) ≤ (n.choose ((n + 1) / 2) : ℝ) := by
  have hsum : ∑ k ∈ range (n + 1), n.choose k = 2 ^ n := Nat.sum_range_choose n
  have hmax : ∀ k ∈ range (n + 1), n.choose k ≤ n.choose ((n + 1) / 2) := fun k _ ↦ by
    have h1 := Nat.choose_le_middle k n
    have heq : n.choose (n / 2) = n.choose ((n + 1) / 2) := by
      by_cases hev : n % 2 = 0
      · congr 1; omega
      · rw [← Nat.choose_symm (by omega : n / 2 ≤ n)]
        congr 1; omega
    exact heq ▸ h1
  have hle : 2 ^ n ≤ (n + 1) * n.choose ((n + 1) / 2) := by
    calc 2 ^ n = ∑ k ∈ range (n + 1), n.choose k := hsum.symm
      _ ≤ ∑ _k ∈ range (n + 1), n.choose ((n + 1) / 2) := sum_le_sum hmax
      _ = (n + 1) * n.choose ((n + 1) / 2) := by rw [sum_const, card_range, smul_eq_mul]
  rw [div_le_iff₀ (by positivity)]
  have hR : (2 : ℝ) ^ n ≤ ((n : ℝ) + 1) * (n.choose ((n + 1) / 2) : ℝ) := by exact_mod_cast hle
  linarith

/-- **Proposition 10 (`prop:monotonemaj`)**: For every `n ≥ 2`, the minimum size `S` of a
depth-three monotone circuit with bottom fan-in at most `2` computing `MAJ_n` satisfies
`2^{n/2} / (2 (n + 1) (n^2 + 1)) ≤ S ≤ 2 (n + 1) (1 + n ln 2) · 2^{n/2}`,
that is, `S = Θ̃(2^{n/2})`. -/
theorem prop_monotone_maj_bottom_two {n : ℕ} (hn : 2 ≤ n) :
    (2 : ℝ) ^ ((n : ℝ) / 2) / (2 * ((n : ℝ) + 1) * ((n : ℝ) ^ 2 + 1)) ≤
        (minMonotoneBottomTwoCircuitSize (majority n) : ℝ) ∧
      (minMonotoneBottomTwoCircuitSize (majority n) : ℝ) ≤
        2 * ((n : ℝ) + 1) * (1 + (n : ℝ) * Real.log 2) * (2 : ℝ) ^ ((n : ℝ) / 2) := by
  classical
  have hn1 : 1 ≤ n := by omega
  have hadm := admissible_monotoneTwoCnf_majority hn1
  have ⟨hdualLow, hdualUp⟩ := hadm.duality
  have hDhard := hardest_dist_majority_of_monotone_relabel hn1 hadm (fun _ ↦ rfl) (fun _ ↦ rfl)
    (fun _ h ↦ h.1) (fun σ φ h ↦ ⟨h.1.relabel σ, fun c hc ↦ by
      obtain ⟨c₀, hc₀, rfl⟩ := List.mem_map.mp hc
      simpa [Clause.length_relabel] using h.2 c₀ hc₀⟩)
  -- Step 1: Upper bound on `D(MAJ_n)` for monotone 2-CNFs via Zykov's theorem.
  have hDle : (monotoneTwoCnfClass n).maxOneSidedCorr (majority n) ≤
      (2 * (2 : ℝ) ^ ((n : ℝ) / 2)) / (n.choose ((n + 1) / 2) : ℝ) := by
    rw [hDhard]
    refine hadm.corrAtDist_le (middleSliceDist hn1) fun φ hφ ↦ ?_
    rw [CircuitClass.corrPerSize_eq, monotoneTwoCnfClass_eval, monotoneTwoCnfClass_size,
      probEvent_middleSliceDist hn1]
    by_cases hlen0 : φ.length = 0
    · rw [hlen0, Nat.cast_zero, div_zero]; positivity
    · have hlen1 : (1 : ℝ) ≤ (φ.length : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hlen0
      have hnum := card_middleSlice_monotoneTwoCnf_le hn hφ
      have hchoosePos : (0 : ℝ) < (n.choose ((n + 1) / 2) : ℝ) :=
        Nat.cast_pos.mpr (Nat.choose_pos (by omega))
      calc (#((weightLayer n ((n + 1) / 2)).filter fun x ↦ φ.eval x = true) : ℝ) /
              (n.choose ((n + 1) / 2) : ℝ) / (φ.length : ℝ)
          ≤ (#((weightLayer n ((n + 1) / 2)).filter fun x ↦ φ.eval x = true) : ℝ) /
              (n.choose ((n + 1) / 2) : ℝ) / 1 := by gcongr
        _ = (#((weightLayer n ((n + 1) / 2)).filter fun x ↦ φ.eval x = true) : ℝ) /
              (n.choose ((n + 1) / 2) : ℝ) := div_one _
        _ ≤ 2 * (2 : ℝ) ^ ((n : ℝ) / 2) / (n.choose ((n + 1) / 2) : ℝ) := by gcongr
  -- Step 2: Formula size lower bound from Duality + Zykov.
  have hDpos : 0 < (monotoneTwoCnfClass n).maxOneSidedCorr (majority n) := hadm.maxOneSidedCorr_pos
  have hchoosePos : (0 : ℝ) < (n.choose ((n + 1) / 2) : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have hformLow : (2 : ℝ) ^ ((n : ℝ) / 2) / (2 * ((n : ℝ) + 1)) ≤
      ((monotoneTwoCnfClass n).minOrSize (majority n) : ℝ) := by
    have h1 : (n.choose ((n + 1) / 2) : ℝ) / (2 * (2 : ℝ) ^ ((n : ℝ) / 2)) ≤
        ((monotoneTwoCnfClass n).maxOneSidedCorr (majority n))⁻¹ := by
      rw [← one_div, div_le_div_iff₀ (by positivity) hDpos, one_mul]
      exact (mul_comm _ _).trans_le ((le_div_iff₀ hchoosePos).mp hDle)
    have h2 : (2 : ℝ) ^ n = (2 : ℝ) ^ ((n : ℝ) / 2) * (2 : ℝ) ^ ((n : ℝ) / 2) := by
      rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2), ← Real.rpow_natCast]
      congr 1; ring
    have hmid := two_pow_div_le_choose_middle n
    have h3 : (2 : ℝ) ^ ((n : ℝ) / 2) / (2 * ((n : ℝ) + 1)) ≤
        (n.choose ((n + 1) / 2) : ℝ) / (2 * (2 : ℝ) ^ ((n : ℝ) / 2)) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have hmul : (2 : ℝ) ^ n ≤ ((n : ℝ) + 1) * (n.choose ((n + 1) / 2) : ℝ) := by
        have := (div_le_iff₀ (by positivity)).mp hmid
        linarith
      nlinarith [h2]
    exact h3.trans (h1.trans hdualLow)
  -- Step 3: Formula size upper bound from Duality + matching lower bound on `D(MAJ_n)`.
  have hformUp : ((monotoneTwoCnfClass n).minOrSize (majority n) : ℝ) ≤
      ((n : ℝ) + 1) * (1 + (n : ℝ) * Real.log 2) * (2 : ℝ) ^ ((n : ℝ) / 2) := by
    have hDge := matching_lower_bound_corr hn
    have hinvLe : ((monotoneTwoCnfClass n).maxOneSidedCorr (majority n))⁻¹ ≤
        (((n : ℝ) + 1) / 2 * (n.choose ((n + 1) / 2) : ℝ)) / (2 : ℝ) ^ (n / 2) := by
      rw [inv_le_iff_one_le_mul₀' hDpos]
      have hmul := mul_le_mul_of_nonneg_left hDge
        (show 0 ≤ (((n : ℝ) + 1) / 2 * (n.choose ((n +
          1) / 2) : ℝ)) / (2 : ℝ) ^ (n / 2) by positivity)
      have h1 : (((n : ℝ) + 1) / 2 * (n.choose ((n + 1) / 2) : ℝ)) / (2 : ℝ) ^ (n / 2) *
          ((2 : ℝ) ^ (n / 2) / (((n : ℝ) + 1) / 2 * (n.choose ((n + 1) / 2) : ℝ))) = 1 := by
        field_simp
      linarith
    have hchooseLe : (n.choose ((n + 1) / 2) : ℝ) ≤ (2 : ℝ) ^ n := by
      have : n.choose ((n + 1) / 2) ≤ 2 ^ n := by
        rw [← Nat.sum_range_choose n]
        exact single_le_sum (fun _ _ ↦ Nat.zero_le _) (mem_range.mpr (by omega))
      exact_mod_cast this
    have hpowRatio : (2 : ℝ) ^ n / (2 : ℝ) ^ (n / 2) ≤ 2 * (2 : ℝ) ^ ((n : ℝ) / 2) := by
      have h1 : (n : ℝ) - (n / 2 : ℕ) ≤ (n : ℝ) / 2 + 1 := by
        have : n ≤ 2 * (n / 2) + 1 := by omega
        have hR : (n : ℝ) ≤ 2 * ((n / 2 : ℕ) : ℝ) + 1 := by exact_mod_cast this
        linarith
      rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_sub (by norm_num : (0 : ℝ) < 2)]
      calc (2 : ℝ) ^ ((n : ℝ) - ((n / 2 : ℕ) : ℝ))
          ≤ (2 : ℝ) ^ ((n : ℝ) / 2 + 1) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) h1
        _ = (2 : ℝ) ^ ((n : ℝ) / 2) * 2 := by rw [Real.rpow_add (by norm_num), Real.rpow_one]
        _ = 2 * (2 : ℝ) ^ ((n : ℝ) / 2) := mul_comm _ _
    have hinvLe2 : ((monotoneTwoCnfClass n).maxOneSidedCorr (majority n))⁻¹ ≤
        ((n : ℝ) + 1) * (2 : ℝ) ^ ((n : ℝ) / 2) := by
      calc ((monotoneTwoCnfClass n).maxOneSidedCorr (majority n))⁻¹
          ≤ (((n : ℝ) + 1) / 2 * (n.choose ((n + 1) / 2) : ℝ)) / (2 : ℝ) ^ (n / 2) := hinvLe
        _ ≤ (((n : ℝ) + 1) / 2 * (2 : ℝ) ^ n) / (2 : ℝ) ^ (n / 2) := by gcongr
        _ = ((n : ℝ) + 1) / 2 * ((2 : ℝ) ^ n / (2 : ℝ) ^ (n / 2)) := by ring
        _ ≤ ((n : ℝ) + 1) / 2 * (2 * (2 : ℝ) ^ ((n : ℝ) / 2)) := by gcongr
        _ = ((n : ℝ) + 1) * (2 : ℝ) ^ ((n : ℝ) / 2) := by ring
    calc ((monotoneTwoCnfClass n).minOrSize (majority n) : ℝ)
        ≤ (1 + (n : ℝ) * Real.log 2) *
            ((monotoneTwoCnfClass n).maxOneSidedCorr (majority n))⁻¹ := hdualUp
      _ ≤ (1 + (n : ℝ) * Real.log 2) * (((n : ℝ) + 1) * (2 : ℝ) ^ ((n : ℝ) / 2)) :=
          mul_le_mul_of_nonneg_left hinvLe2 (by positivity)
      _ = ((n : ℝ) + 1) * (1 + (n : ℝ) * Real.log 2) * (2 : ℝ) ^ ((n : ℝ) / 2) := by ring
  -- Step 4: Relate depth-3 circuit size and formula size for bottom fan-in `≤ 2` (PSZ00 Prop 2.2):
  -- `formulaSize ≤ circuitSize * (n^2 + 1)` and `circuitSize ≤ 2 * formulaSize`.
  have hCircNe : ∃ Fs : DepthThreeFormula n,
      (∀ φ ∈ Fs, IsMonotoneCNF φ ∧ ∀ c ∈ φ, c.length ≤ 2) ∧
      (∀ x, Fs.eval x = majority n x) := by
    obtain ⟨Fs, hmem, hev, _⟩ := hadm.exists_orFormula_of_minOrSize
    exact ⟨Fs, hmem, fun x ↦ by rw [DepthThreeFormula.eval_eq_any]; exact hev x⟩
  have hCircLower : ((monotoneTwoCnfClass n).minOrSize (majority n) : ℝ) ≤
      (minMonotoneBottomTwoCircuitSize (majority n) : ℝ) * ((n : ℝ) ^ 2 + 1) := by
    obtain ⟨Fs, hmem, hev, hsz⟩ := exists_of_minMonotoneBottomTwoCircuitSize hCircNe
    -- Deduplicate clauses inside each CNF `φ ∈ Fs` by their variable finset: at most `n^2 + 1`!
    let dedup (φ : CNF (Fin n)) : CNF (Fin n) :=
      (φ.map fun c ↦ (c.map Prod.fst).toFinset).toFinset.toList.map fun e ↦
        e.toList.map fun v ↦ (v, true)
    let Fs' : DepthThreeFormula n := Fs.map dedup
    have hdedupMem : ∀ φ ∈ Fs, dedup φ ∈ (monotoneTwoCnfClass n).mem := by
      intro φ hφ
      refine ⟨isMonotoneCNF_iff.mpr fun c hc ↦ ?_, fun c hc ↦ ?_⟩
      · obtain ⟨e, _, rfl⟩ := List.mem_map.mp hc
        refine isMonotoneClause_iff.mpr fun l hl ↦ ?_
        obtain ⟨_, _, rfl⟩ := List.mem_map.mp hl; rfl
      · obtain ⟨e, he, rfl⟩ := List.mem_map.mp hc
        obtain ⟨c₀, hc₀, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp (mem_toList.mp he))
        rw [List.length_map, length_toList]
        exact (List.toFinset_card_le _).trans ((List.length_map _).trans_le ((hmem φ hφ).2 c₀ hc₀))
    have hdedupEval : ∀ φ ∈ Fs, ∀ x, (dedup φ).eval x = φ.eval x := by
      intro φ hφ x
      rw [Bool.eq_iff_iff, CNF.eval_eq_true_iff, CNF.eval_eq_true_iff]
      simp only [dedup, List.mem_map, mem_toList, List.mem_toFinset]
      constructor
      · intro h c hc
        have hev := h _ ⟨(c.map Prod.fst).toFinset, ⟨c, hc, rfl⟩, rfl⟩
        obtain ⟨l, hl, hlx⟩ := (Clause.eval_eq_true_iff x _).mp hev
        obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hl
        obtain ⟨l₀, hl₀, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp (mem_toList.mp hv))
        have hpos : l₀.2 = true :=
          isMonotoneClause_iff.mp (isMonotoneCNF_iff.mp (hmem φ hφ).1 c hc) l₀ hl₀
        exact (Clause.eval_eq_true_iff x c).mpr ⟨l₀, hl₀, hlx.trans hpos.symm⟩
      · rintro h _ ⟨e, ⟨c, hc, rfl⟩, rfl⟩
        obtain ⟨l₀, hl₀, hl₀x⟩ := (Clause.eval_eq_true_iff x c).mp (h c hc)
        have hpos : l₀.2 = true :=
          isMonotoneClause_iff.mp (isMonotoneCNF_iff.mp (hmem φ hφ).1 c hc) l₀ hl₀
        exact (Clause.eval_eq_true_iff x _).mpr
          ⟨(l₀.1, true), List.mem_map.mpr ⟨l₀.1, mem_toList.mpr (List.mem_toFinset.mpr
            (List.mem_map.mpr ⟨l₀, hl₀, rfl⟩)), rfl⟩, hl₀x.trans hpos⟩
    have hdedupLen : ∀ φ ∈ Fs, (dedup φ).length ≤ n ^ 2 + 1 := by
      intro φ hφ
      rw [List.length_map, length_toList]
      -- Every element `e` has `#e ≤ 2`, so `#e ∈ {0, 1, 2}`, total subsets `≤ 1 + n + n^2`!
      -- Even tighter: map each nonempty `e` (size 1 or 2) to a pair `(a, b) ∈ Fin n × Fin n`!
      set S := (φ.map fun c ↦ (c.map Prod.fst).toFinset).toFinset
      have hcardSub : ∀ e ∈ S, e.card ≤ 2 := fun e he ↦ by
        obtain ⟨c₀, hc₀, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp he)
        exact (List.toFinset_card_le _).trans ((List.length_map _).trans_le ((hmem φ hφ).2 c₀ hc₀))
      have hneBound : #(S.erase ∅) ≤ n ^ 2 := by
        let toPair (e : Finset (Fin n)) : Fin n × Fin n :=
          match e.toList with
          | [a] => (a, a)
          | [a, b] => (a, b)
          | _ => (⟨0, by omega⟩, ⟨0, by omega⟩)
        have hinj : Set.InjOn toPair (S.erase ∅ : Set (Finset (Fin n))) := by
          intro e₁ h1 e₂ h2 heq
          have h1ne : e₁ ≠ ∅ := (mem_erase.mp h1).1
          have h2ne : e₂ ≠ ∅ := (mem_erase.mp h2).1
          have h1le : e₁.toList.length ≤ 2 := by
            rw [length_toList]; exact hcardSub e₁ (mem_erase.mp h1).2
          have h2le : e₂.toList.length ≤ 2 := by
            rw [length_toList]; exact hcardSub e₂ (mem_erase.mp h2).2
          have h1pos : 0 < e₁.toList.length := by
            rw [length_toList]; exact card_pos.mpr (nonempty_iff_ne_empty.mpr h1ne)
          have h2pos : 0 < e₂.toList.length := by
            rw [length_toList]; exact card_pos.mpr (nonempty_iff_ne_empty.mpr h2ne)
          have hnodup1 : e₁.toList.Nodup := nodup_toList e₁
          have hnodup2 : e₂.toList.Nodup := nodup_toList e₂
          have hmemEq : ∀ e : Finset (Fin n), ∀ x, x ∈ e ↔ x ∈ e.toList :=
            fun e x ↦ (mem_toList).symm
          rcases hL1 : e₁.toList with _ | ⟨a₁, _ | ⟨b₁, _ | _⟩⟩ <;>
            rcases hL2 : e₂.toList with _ | ⟨a₂, _ | ⟨b₂, _ | _⟩⟩ <;>
            rw [hL1] at h1pos h1le hnodup1 <;> rw [hL2] at h2pos h2le hnodup2
          all_goals try (
            simp only [List.length_nil, List.length_cons] at h1pos h2pos h1le h2le; omega)
          · simp only [toPair, hL1, hL2, Prod.mk.injEq] at heq
            obtain ⟨rfl, _⟩ := heq; ext x; simp [hmemEq, hL1, hL2]
          · simp only [toPair, hL1, hL2, Prod.mk.injEq] at heq
            obtain ⟨rfl, rfl⟩ := heq
            exact ((List.nodup_cons.mp hnodup2).1 List.mem_cons_self).elim
          · simp only [toPair, hL1, hL2, Prod.mk.injEq] at heq
            obtain ⟨rfl, rfl⟩ := heq
            exact ((List.nodup_cons.mp hnodup1).1 List.mem_cons_self).elim
          · simp only [toPair, hL1, hL2, Prod.mk.injEq] at heq
            obtain ⟨rfl, rfl⟩ := heq; ext x; simp [hmemEq, hL1, hL2]
        have hle := card_le_card_of_injOn toPair (fun _ _ ↦ mem_univ _) hinj
        simpa [Fintype.card_prod, Fintype.card_fin, sq] using hle
      have htot : #S ≤ #(S.erase ∅) + 1 := by
        by_cases h0 : (∅ : Finset (Fin n)) ∈ S
        · rw [card_erase_add_one h0]
        · rw [erase_eq_of_notMem h0]; omega
      omega
    have hFs'mem : ∀ φ ∈ Fs', φ ∈ (monotoneTwoCnfClass n).mem := by
      intro φ hφ
      obtain ⟨φ₀, hφ₀, rfl⟩ := List.mem_map.mp hφ
      exact hdedupMem φ₀ hφ₀
    have hFs'ev : ∀ x, (Fs'.any fun φ ↦ φ.eval x) = majority n x := by
      intro x
      rw [← hev x, DepthThreeFormula.eval_eq_any, Bool.eq_iff_iff, List.any_eq_true,
        List.any_eq_true]
      simp only [Fs', List.mem_map]
      constructor
      · rintro ⟨_, ⟨φ, hφ, rfl⟩, hsat⟩
        exact ⟨φ, hφ, (hdedupEval φ hφ x) ▸ hsat⟩
      · rintro ⟨φ, hφ, hsat⟩
        exact ⟨dedup φ, ⟨φ, hφ, rfl⟩, (hdedupEval φ hφ x).trans hsat⟩
    have hFs'sz : (Fs'.map List.length).sum ≤ Fs.length * (n ^ 2 + 1) := by
      have hsum : ∀ L : List (CNF (Fin n)), (∀ φ ∈ L, (dedup φ).length ≤ n ^ 2 + 1) →
          ((L.map dedup).map List.length).sum ≤ L.length * (n ^ 2 + 1) := by
        intro L hL
        induction L with
        | nil => simp
        | cons φ tl ih =>
          simp only [List.map_cons, List.sum_cons, List.length_cons]
          have h1 := hL φ List.mem_cons_self
          have h2 := ih fun ψ hψ ↦ hL ψ (List.mem_cons_of_mem _ hψ)
          nlinarith
      exact hsum Fs hdedupLen
    have hle1 : (monotoneTwoCnfClass n).minOrSize (majority n) ≤ Fs.length * (n ^ 2 + 1) :=
      (CircuitClass.minOrSize_le hFs'mem hFs'ev).trans hFs'sz
    have hle2 : Fs.length ≤ minMonotoneBottomTwoCircuitSize (majority n) := by
      rw [← hsz, depthThreeCircuitSize_eq]; omega
    have hle3 : (monotoneTwoCnfClass n).minOrSize (majority n) ≤
        minMonotoneBottomTwoCircuitSize (majority n) * (n ^ 2 + 1) :=
      hle1.trans (Nat.mul_le_mul_right _ hle2)
    exact_mod_cast hle3
  have hCircUpper : (minMonotoneBottomTwoCircuitSize (majority n) : ℝ) ≤
      2 * ((monotoneTwoCnfClass n).minOrSize (majority n) : ℝ) := by
    obtain ⟨Fs, hmem, hev, hsz⟩ := hadm.exists_orFormula_of_minOrSize
    -- Drop any empty CNF (none can exist since `MAJ_n` is nonconstant!).
    have hnonnil : ∀ φ ∈ Fs, 1 ≤ φ.length := by
      intro φ hφ
      by_contra h0
      have hnil : φ = [] := List.eq_nil_of_length_eq_zero (by omega)
      have hfalse : majority n (fun _ ↦ false) = false := by
        rw [← Bool.not_eq_true, majority_eq_true_iff, weight]; simp; omega
      have htrue : majority n (fun _ ↦ false) = true := by
        rw [← hev (fun _ ↦ false)]
        exact List.any_eq_true.mpr ⟨φ, hφ, by simp [monotoneTwoCnfClass_eval, hnil]⟩
      exact Bool.noConfusion (htrue.symm.trans hfalse)
    have hlenLe : Fs.length ≤ (Fs.map List.length).sum := by
      clear hev hsz hmem
      induction Fs with
      | nil => simp
      | cons φ tl ih =>
        simp only [List.length_cons, List.map_cons, List.sum_cons]
        have h1 := hnonnil φ List.mem_cons_self
        have h2 := ih fun ψ hψ ↦ hnonnil ψ (List.mem_cons_of_mem _ hψ)
        omega
    have hclLe : #(Fs.flatten.map List.toFinset).toFinset ≤ (Fs.map List.length).sum := by
      calc #(Fs.flatten.map List.toFinset).toFinset
          ≤ (Fs.flatten.map List.toFinset).length := List.toFinset_card_le _
        _ = Fs.flatten.length := List.length_map _
        _ = (Fs.map List.length).sum := List.length_flatten
    have hle : minMonotoneBottomTwoCircuitSize (majority n) ≤ 2 * (Fs.map List.length).sum := by
      have h1 : minMonotoneBottomTwoCircuitSize (majority n) ≤ depthThreeCircuitSize Fs :=
        minMonotoneBottomTwoCircuitSize_le hmem
          (fun x ↦ by rw [DepthThreeFormula.eval_eq_any]; exact hev x)
      rw [depthThreeCircuitSize_eq] at h1
      omega
    have hszEq : (monotoneTwoCnfClass n).size = List.length := funext (monotoneTwoCnfClass_size n)
    rw [hszEq] at hsz
    rw [hsz] at hle
    exact_mod_cast hle
  constructor
  · rw [div_le_iff₀ (by positivity)]
    have hmul := mul_le_mul_of_nonneg_right hformLow (show 0 ≤ 2 * ((n : ℝ) + 1) by positivity)
    have hsimp : (2 : ℝ) ^ ((n : ℝ) / 2) / (2 * ((n : ℝ) + 1)) * (2 * ((n : ℝ) + 1)) =
        (2 : ℝ) ^ ((n : ℝ) / 2) := by field_simp
    rw [hsimp] at hmul
    nlinarith
  · calc (minMonotoneBottomTwoCircuitSize (majority n) : ℝ)
        ≤ 2 * ((monotoneTwoCnfClass n).minOrSize (majority n) : ℝ) := hCircUpper
      _ ≤ 2 * (((n : ℝ) + 1) * (1 + (n : ℝ) * Real.log 2) * (2 : ℝ) ^ ((n : ℝ) / 2)) := by
          gcongr
      _ = 2 * ((n : ℝ) + 1) * (1 + (n : ℝ) * Real.log 2) * (2 : ℝ) ^ ((n : ℝ) / 2) := by ring

end Papers.arxiv_1705_03588
