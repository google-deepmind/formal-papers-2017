module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Attila Joó, "On partitioning the edges of
   an infinite digraph into directed cycles", arXiv:1704.08830 (v5),
   https://arxiv.org/abs/1704.08830. Original paper copyright (c) 2017 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1704_08830.CountablePartition
public import Papers.arxiv_1704_08830.SetFormulas

import Mathlib.SetTheory.Cardinal.Arithmetic
import Mathlib.SetTheory.ZFC.Cardinal
import Mathlib.SetTheory.ZFC.Ordinal
import TauCeti.Combinatorics.Graph.Connectivity.EdgeCut
import TauCeti.Combinatorics.Graph.Delete

/-!
# Walk Reflection and Countable Elementary Submodel Base Cases

This module establishes first-order walk and reachable-set reflection into `paperSigma`-elementary
submodels `M : ZFSet.{u}` for small directed and undirected multigraphs on `ZFSet.{u}`, and deduces
the countable submodel base cases ($|M| = \aleph_0$) of Lemma 7 and Nash-Williams's undirected
cycle-decomposition theorem (Theorem 1) in Attila Joó's paper (`arXiv:1704.08830v5`,
*Advances in Combinatorics*, 2021, No. 2, `doi:10.19086/aic.18702`) under standard Lean axioms.

## Main declarations

* `Papers.arxiv_1704_08830.IsSigmaElementary.exists_directedWalk_in_model`: reflection of
  oriented walks avoiding an encoded edge set `zF₀ ∈ M` into `M`.
* `Papers.arxiv_1704_08830.IsSigmaElementary.exists_walk_in_model`: reflection of undirected
  walks avoiding an encoded edge set `zF₀ ∈ M` into `M`.
* `Papers.arxiv_1704_08830.IsSigmaElementary.exists_dirReachSet_mem`: definability and membership
  in `M` of the set `Y` of vertices reachable by oriented walks from `zS ∈ M` avoiding `zF₀ ∈ M`.
* `Papers.arxiv_1704_08830.countable_base_case_dicycle`: countable submodel base case
  ($|M| = \aleph_0$) of Lemma 7 for cut-balanced digraphs.
* `Papers.arxiv_1704_08830.countable_base_case_cycle`: countable submodel base case
  ($|M| = \aleph_0$) of Theorem 1 (Nash-Williams's undirected cycle-partition theorem).

## Source correspondence

Source file: `Dicycle_Partition.tex` (`arXiv:1704.08830v5`):

* Section 4, Lemma 7 countable case (lines 348--375):
  `IsSigmaElementary.exists_directedWalk_in_model`,
  `IsSigmaElementary.exists_dirReachSet_mem`,
  `countable_base_case_dicycle`.
* Section 1, Theorem 1 countable submodel base case (lines 117--119):
  `IsSigmaElementary.exists_walk_in_model`,
  `countable_base_case_cycle`.
-/

public section

namespace Papers.arxiv_1704_08830

open Cardinal Function Set
open scoped Graph ZFSet

universe u

/-! ### Private Walk Encoding and Decoding Helpers -/

section PrivateWalkHelpers

private lemma mk_coe_zfset (M : ZFSet.{u}) :
    #(M : Set ZFSet.{u}) = Cardinal.lift.{u + 1, u} M.card := by
  rw [← ZFSet.cardinalMk_coe_sort]
  exact Cardinal.mk_congr (Equiv.refl _)

private lemma mk_coe_finset_eq {α : Type*} (s : Finset α) :
    #(s : Set α) = (s.card : Cardinal) := by
  rw [← Cardinal.mk_coe_finset]
  exact Cardinal.mk_congr (Equiv.refl _)

private lemma natCast_add_one_le_of_lt.{v} {m : ℕ} {κ : Cardinal.{v}}
    (h : (m : Cardinal.{v}) < κ) : ((m + 1 : ℕ) : Cardinal.{v}) ≤ κ := by
  rcases lt_or_ge κ ℵ₀ with hκ | hκ
  · obtain ⟨k, rfl⟩ := Cardinal.lt_aleph0.mp hκ
    norm_cast at h ⊢
  · exact Cardinal.natCast_lt_aleph0.le.trans hκ

private def walkVert {α β : Type*} {H : Graph α β} : ∀ {a b : α}, H.Walk a b → ℕ → α
  | a, _, .nil, _ => a
  | a, _, .cons _ _ _, 0 => a
  | _, _, .cons _ _ q, n + 1 => walkVert q n

private lemma walkVert_zero {α β : Type*} {H : Graph α β} {a b : α} (p : H.Walk a b) :
    walkVert p 0 = a := by
  cases p <;> rfl

private lemma walkVert_length {α β : Type*} {H : Graph α β} :
    ∀ {a b : α} (p : H.Walk a b), walkVert p p.length = b
  | _, _, .nil => by simp [walkVert]
  | _, _, .cons _ _ q => by simp [walkVert, walkVert_length q]

private lemma walkVert_mem_vertexSet {α β : Type*} {H : Graph α β} :
    ∀ {a b : α} (p : H.Walk a b), a ∈ V(H) → ∀ j : ℕ, walkVert p j ∈ V(H)
  | _, _, .nil, ha, _ => ha
  | _, _, .cons _ _ _, ha, 0 => ha
  | _, _, .cons _ h q, _, n + 1 => walkVert_mem_vertexSet q h.right_mem n

private def WalkAllSteps {α β : Type*} {H : Graph α β} (R : β → α → α → Prop) :
    ∀ {a b : α}, H.Walk a b → Prop
  | _, _, .nil => True
  | a, _, @Graph.Walk.cons _ _ _ _ c _ e _ q => R e a c ∧ WalkAllSteps R q

@[simp]
private lemma walkAllSteps_nil {α β : Type*} {H : Graph α β} (R : β → α → α → Prop) (a : α) :
    WalkAllSteps (H := H) R (.nil : H.Walk a a) :=
  trivial

@[simp]
private lemma walkAllSteps_cons {α β : Type*} {H : Graph α β} (R : β → α → α → Prop)
    {a c b : α} (e : β) (h : H.IsLink e a c) (q : H.Walk c b) :
    WalkAllSteps R (.cons e h q) ↔ R e a c ∧ WalkAllSteps R q :=
  Iff.rfl

private lemma walkAllSteps_append {α β : Type*} {H : Graph α β} {R : β → α → α → Prop}
    {a b c : α} (p : H.Walk a b) (q : H.Walk b c)
    (hp : WalkAllSteps R p) (hq : WalkAllSteps R q) : WalkAllSteps R (p.append q) := by
  induction p with
  | nil => simpa using hq
  | cons e _ _ ih =>
    rw [walkAllSteps_cons] at hp
    simpa [Graph.Walk.cons_append] using ⟨hp.1, ih q hp.2 hq⟩

private lemma walkAllSteps_link {G : Graph ZFSet.{u} ZFSet.{u}} {F : Set ZFSet.{u}}
    {a b : ZFSet.{u}} (p : (G.deleteEdges F).Walk a b) : WalkAllSteps G.IsLink p := by
  induction p with
  | nil => simp
  | cons e h _ ih =>
    rw [Graph.deleteEdges_isLink] at h
    exact (walkAllSteps_cons _ e _ _).mpr ⟨h.1, ih⟩

private lemma walkAllSteps_arc_iff {G : Graph ZFSet.{u} ZFSet.{u}} {o : G.Orientation}
    {F : Set ZFSet.{u}} {a b : ZFSet.{u}} (p : (G.deleteEdges F).Walk a b) :
    WalkAllSteps (fun e x y ↦ ∃ he : e ∈ E(G),
      (o.tail ⟨e, he⟩ : ZFSet.{u}) = x ∧ (o.head ⟨e, he⟩ : ZFSet.{u}) = y) p ↔
      p.FollowsOrientation (o.restrict Graph.deleteEdges_le) := by
  induction p with
  | nil => simp
  | cons e h _ ih =>
    rw [walkAllSteps_cons, Graph.Walk.followsOrientation_cons, ih,
      Graph.Orientation.coe_restrict_tail, Graph.Orientation.coe_restrict_head]
    have heG : e ∈ E(G) := Graph.deleteEdges_le.edgeSet_mono h.edge_mem
    exact ⟨fun ⟨⟨_, ht, hh⟩, hq⟩ ↦ ⟨ht, hh, hq⟩, fun ⟨ht, hh, hq⟩ ↦ ⟨⟨heG, ht, hh⟩, hq⟩⟩

private lemma walkVert_step {α β : Type*} {H : Graph α β} {R : β → α → α → Prop}
    {a b : α} (p : H.Walk a b) (hp : WalkAllSteps R p) :
    ∀ j < p.length,
      ∃ e : β, H.IsLink e (walkVert p j) (walkVert p (j + 1)) ∧
        R e (walkVert p j) (walkVert p (j + 1)) := by
  induction p with
  | nil =>
    intro j hj
    rw [Graph.Walk.length_nil] at hj
    exact absurd hj (Nat.not_lt_zero _)
  | cons e h _ ih =>
    rw [walkAllSteps_cons] at hp
    intro j hj
    rw [Graph.Walk.length_cons] at hj
    cases j with
    | zero =>
      refine ⟨e, ?_, ?_⟩
      · simpa [walkVert, walkVert_zero] using h
      · simpa [walkVert, walkVert_zero] using hp.1
    | succ n =>
      simpa [walkVert] using ih hp.2 n (Nat.lt_of_succ_lt_succ hj)

private noncomputable def encodeWalkSeq {G : Graph ZFSet.{u} ZFSet.{u}} {zF₀ s w : ZFSet.{u}}
    (p : (G.deleteEdges (zF₀ : Set ZFSet.{u})).Walk s w) : ZFSet.{u} := by
  classical
  exact encodeFinset (Finset.univ.image fun j : Fin (p.length + 1) ↦
    ZFSet.pair ((j.1 : Ordinal.{u}).toZFSet) (walkVert p j.1))

private lemma pair_mem_encodeWalkSeq_iff {G : Graph ZFSet.{u} ZFSet.{u}} {zF₀ s w i x : ZFSet.{u}}
    (p : (G.deleteEdges (zF₀ : Set ZFSet.{u})).Walk s w) :
    ZFSet.pair i x ∈ encodeWalkSeq p ↔
      ∃ j : Fin (p.length + 1), ((j.1 : Ordinal.{u}).toZFSet) = i ∧ walkVert p j.1 = x := by
  classical
  simp [encodeWalkSeq, ZFSet.pair_inj]

private lemma isWalkSeq_encodeWalkSeq {G : Graph ZFSet.{u} ZFSet.{u}} {hG : IsSmallGraph G}
    {R : ZFSet.{u} → ZFSet.{u} → ZFSet.{u} → Prop} {zR zF₀ s w : ZFSet.{u}}
    (hzR : ∀ e x y : ZFSet.{u}, ZFSet.pair e (ZFSet.pair x y) ∈ zR ↔ R e x y)
    (hsV : s ∈ V(G)) (p : (G.deleteEdges (zF₀ : Set ZFSet.{u})).Walk s w)
    (hpR : WalkAllSteps R p) :
    IsWalkSeq (encodeVertexSet G hG) zR zF₀ ((p.length : Ordinal.{u}).toZFSet) s w
      (encodeWalkSeq p) := by
  rw [isWalkSeq_def]
  have hsV' : s ∈ V(G.deleteEdges (zF₀ : Set ZFSet.{u})) := by simpa using hsV
  have hwV : w ∈ V(G) := by
    have := walkVert_mem_vertexSet p hsV' p.length
    rwa [walkVert_length, Graph.vertexSet_deleteEdges] at this
  refine ⟨⟨p.length, rfl⟩, mem_encodeVertexSet_iff.mpr hsV, mem_encodeVertexSet_iff.mpr hwV,
    ?_, ?_, ?_, ?_⟩
  · rw [pair_mem_encodeWalkSeq_iff]
    exact ⟨⟨0, Nat.zero_lt_succ _⟩, by simp, walkVert_zero p⟩
  · rw [pair_mem_encodeWalkSeq_iff]
    exact ⟨⟨p.length, Nat.lt_succ_self _⟩, rfl, walkVert_length p⟩
  · intro i _ x₁ _ x₂ _ h₁ h₂
    obtain ⟨j₁, hj₁, rfl⟩ := (pair_mem_encodeWalkSeq_iff p).mp h₁
    obtain ⟨j₂, hj₂, rfl⟩ := (pair_mem_encodeWalkSeq_iff p).mp h₂
    have heq : (j₁.1 : Ordinal.{u}) = (j₂.1 : Ordinal.{u}) :=
      Ordinal.toZFSet_injective (hj₁.trans hj₂.symm)
    have hnat : j₁.1 = j₂.1 := by exact_mod_cast heq
    rw [hnat]
  · intro i hi
    obtain ⟨β, hβ, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hi
    obtain ⟨m, rfl⟩ := Ordinal.lt_omega0.mp (hβ.trans (Ordinal.natCast_lt_omega0 p.length))
    have hm : m < p.length := by exact_mod_cast hβ
    obtain ⟨e, hl, hR⟩ := walkVert_step p hpR m hm
    rw [Graph.deleteEdges_isLink] at hl
    refine ⟨walkVert p m, mem_encodeVertexSet_iff.mpr hl.1.left_mem,
      walkVert p (m + 1), mem_encodeVertexSet_iff.mpr hl.1.right_mem, e,
      (pair_mem_encodeWalkSeq_iff p).mpr ⟨⟨m, Nat.lt_succ_of_lt hm⟩, rfl, rfl⟩, ?_,
      (hzR _ _ _).mpr hR, hl.2⟩
    have hins : insert ((m : Ordinal.{u}).toZFSet) ((m : Ordinal.{u}).toZFSet) =
        (((m + 1 : ℕ) : Ordinal.{u}).toZFSet) := by
      rw [Nat.cast_succ, Ordinal.toZFSet_add_one]
    rw [hins, pair_mem_encodeWalkSeq_iff]
    exact ⟨⟨m + 1, Nat.succ_lt_succ hm⟩, rfl, rfl⟩

private lemma exists_walk_of_isWalkSeq {G : Graph ZFSet.{u} ZFSet.{u}} {hG : IsSmallGraph G}
    {R : ZFSet.{u} → ZFSet.{u} → ZFSet.{u} → Prop} {P : ZFSet.{u} → Prop}
    {zR zF₀ k s w seq : ZFSet.{u}}
    (hzR : ∀ e x y : ZFSet.{u}, ZFSet.pair e (ZFSet.pair x y) ∈ zR ↔ R e x y)
    (hR_link : ∀ {e x y : ZFSet.{u}}, R e x y → G.IsLink e x y)
    (hstepP : ∀ m : ℕ,
      (∃ x y e : ZFSet.{u},
        ZFSet.pair ((m : Ordinal.{u}).toZFSet) x ∈ seq ∧
        ZFSet.pair (((m + 1 : ℕ) : Ordinal.{u}).toZFSet) y ∈ seq ∧
        ZFSet.pair e (ZFSet.pair x y) ∈ zR ∧ e ∉ zF₀) →
      ∃ x y e : ZFSet.{u}, P x ∧ P y ∧ P e ∧
        ZFSet.pair ((m : Ordinal.{u}).toZFSet) x ∈ seq ∧
        ZFSet.pair (((m + 1 : ℕ) : Ordinal.{u}).toZFSet) y ∈ seq ∧
        ZFSet.pair e (ZFSet.pair x y) ∈ zR ∧ e ∉ zF₀)
    (hsP : P s)
    (hseq : IsWalkSeq (encodeVertexSet G hG) zR zF₀ k s w seq) :
    ∃ p : (G.deleteEdges (zF₀ : Set ZFSet.{u})).Walk s w,
      WalkAllSteps R p ∧ (∀ x ∈ p.support, P x) ∧ (∀ e ∈ p.edges, P e) := by
  rw [isWalkSeq_def] at hseq
  obtain ⟨⟨n, rfl⟩, hs_zV, hw_zV, h0, hn, hfun, hstep⟩ := hseq
  have hprefix : ∀ m ≤ n, ∃ v : ZFSet.{u}, v ∈ V(G) ∧ P v ∧
      ZFSet.pair ((m : Ordinal.{u}).toZFSet) v ∈ seq ∧
      ∃ p : (G.deleteEdges (zF₀ : Set ZFSet.{u})).Walk s v,
        WalkAllSteps R p ∧ (∀ x ∈ p.support, P x) ∧ (∀ e ∈ p.edges, P e) := by
    intro m
    induction m with
    | zero =>
      intro _
      refine ⟨s, mem_encodeVertexSet_iff.mp hs_zV, hsP, by simpa using h0, .nil, trivial,
        fun x hx ↦ ?_, fun _ he ↦ absurd he (by simp)⟩
      have hxs : x = s := by simpa using hx
      exact hxs ▸ hsP
    | succ m ih =>
      intro hmn
      have hm_lt : m < n := Nat.lt_of_succ_le hmn
      obtain ⟨v, hvV, _, hv_seq, p, hpR, hp_sup, hp_edg⟩ := ih (Nat.le_of_lt hm_lt)
      have hm_mem : ((m : Ordinal.{u}).toZFSet) ∈ ((n : Ordinal.{u}).toZFSet) :=
        Ordinal.toZFSet_mem_toZFSet_iff.mpr (by exact_mod_cast hm_lt)
      have hins : insert ((m : Ordinal.{u}).toZFSet) ((m : Ordinal.{u}).toZFSet) =
          (((m + 1 : ℕ) : Ordinal.{u}).toZFSet) := by
        rw [Nat.cast_succ, Ordinal.toZFSet_add_one]
      obtain ⟨x₀, _, y₀, _, e₀, hx₀, hy₀, he₀, he₀F⟩ := hstep _ hm_mem
      rw [hins] at hy₀
      obtain ⟨x, y, e, _, hyP, heP, hx_seq, hy_seq, hezR, heF₀⟩ :=
        hstepP m ⟨x₀, y₀, e₀, hx₀, hy₀, he₀, he₀F⟩
      have hR : R e x y := (hzR e x y).mp hezR
      have hl : G.IsLink e x y := hR_link hR
      have hxv : x = v := hfun _ (ZFSet.mem_insert_of_mem _ hm_mem)
        x (mem_encodeVertexSet_iff.mpr hl.left_mem) v (mem_encodeVertexSet_iff.mpr hvV)
        hx_seq hv_seq
      subst hxv
      have hl' : (G.deleteEdges (zF₀ : Set ZFSet.{u})).IsLink e x y := by
        rw [Graph.deleteEdges_isLink]
        exact ⟨hl, heF₀⟩
      refine ⟨y, hl.right_mem, hyP, hy_seq, p.append (.cons e hl' .nil),
        walkAllSteps_append p (.cons e hl' .nil) hpR ((walkAllSteps_cons _ e hl' .nil).mpr
          ⟨hR, trivial⟩),
        fun z hz ↦ ?_, fun f hf ↦ ?_⟩
      · rw [Graph.Walk.support_append] at hz
        rcases List.mem_append.mp hz with hzp | hzy
        · exact hp_sup z hzp
        · simp only [Graph.Walk.support_cons, Graph.Walk.support_nil, List.tail_cons,
            List.mem_singleton] at hzy
          exact hzy ▸ hyP
      · rw [Graph.Walk.edges_append] at hf
        rcases List.mem_append.mp hf with hfp | hfe
        · exact hp_edg f hfp
        · simp only [Graph.Walk.edges_cons, Graph.Walk.edges_nil, List.mem_singleton] at hfe
          exact hfe ▸ heP
  obtain ⟨v, hvV, _, hv_seq, p, hpR, hp_sup, hp_edg⟩ := hprefix n le_rfl
  have hvw : v = w := hfun _ (ZFSet.mem_insert _ _)
    v (mem_encodeVertexSet_iff.mpr hvV) w hw_zV hv_seq hn
  subst hvw
  exact ⟨p, hpR, hp_sup, hp_edg⟩

end PrivateWalkHelpers

/-! ### Section 1: Directed and Undirected Walk Reflection into `M` -/

section WalkReflection

/-- If some vertex in `zS ∈ M` reaches `w ∈ M` by an oriented walk in `G.deleteEdges zF₀`
(`zF₀ ∈ M`, `encodeDigraph o hG ∈ M`), then some `s ∈ zS ∩ M` reaches `w` by an oriented walk in
`G.deleteEdges zF₀` whose vertices and edges all belong to `M`. -/
theorem IsSigmaElementary.exists_directedWalk_in_model {M : ZFSet.{u}}
    (hM : IsSigmaElementary paperSigma M)
    {G : Graph ZFSet.{u} ZFSet.{u}} {o : G.Orientation} {hG : IsSmallGraph G}
    (hzD : encodeDigraph o hG ∈ M) {zS zF₀ w : ZFSet.{u}}
    (hzSM : zS ∈ M) (hzF₀M : zF₀ ∈ M) (hwM : w ∈ M)
    (hsV : ∀ s ∈ zS, s ∈ V(G))
    (hex : ∃ s ∈ zS, ∃ p : (G.deleteEdges (zF₀ : Set ZFSet.{u})).Walk s w,
      p.FollowsOrientation (o.restrict Graph.deleteEdges_le)) :
    ∃ s ∈ zS, s ∈ M ∧ ∃ p : (G.deleteEdges (zF₀ : Set ZFSet.{u})).Walk s w,
      p.FollowsOrientation (o.restrict Graph.deleteEdges_le) ∧
      (∀ x ∈ p.support, x ∈ M) ∧ (∀ e ∈ p.edges, e ∈ M) := by
  obtain ⟨hzG, hzAM⟩ := hM.mem_of_pair_mem (encodeDigraph_def o hG ▸ hzD)
  obtain ⟨hzVM, _⟩ := hM.mem_of_pair_mem (encodeGraph_def G hG ▸ hzG)
  obtain ⟨s₀, hs₀S, p₀, hp₀⟩ := hex
  have hseq₀ := isWalkSeq_encodeWalkSeq (hG := hG) (zR := encodeArcSet o hG)
    (fun _ _ _ ↦ pair_mem_encodeArcSet_iff) (hsV s₀ hs₀S) p₀
    ((walkAllSteps_arc_iff p₀).mpr hp₀)
  obtain ⟨s, hsS, hsM, k, _, seq, hseqM, hseq⟩ :=
    hM.reflect_reachWalkSeq hzVM hzSM hzAM hzF₀M hwM ⟨s₀, hs₀S, _, _, hseq₀⟩
  obtain ⟨p, hpR, hp_sup, hp_edg⟩ := exists_walk_of_isWalkSeq (P := (· ∈ M))
    (fun _ _ _ ↦ pair_mem_encodeArcSet_iff)
    (fun ⟨he, ht, hh⟩ ↦ ht ▸ hh ▸ o.isLink ⟨_, he⟩)
    (fun m hex_m ↦ by
      obtain ⟨x, hxM, y, hyM, e, heM, hm⟩ := hM.reflect_walkStep hseqM hzAM hzF₀M
        (hM.natCast_toZFSet_mem m) (hM.natCast_toZFSet_mem (m + 1)) hex_m
      exact ⟨x, y, e, hxM, hyM, heM, hm⟩)
    hsM hseq
  exact ⟨s, hsS, hsM, p, (walkAllSteps_arc_iff p).mp hpR, hp_sup, hp_edg⟩

/-- If some vertex in `zS ∈ M` reaches `w ∈ M` in `G.deleteEdges zF₀` (`zF₀ ∈ M`,
`encodeGraph G hG ∈ M`), then some `s ∈ zS ∩ M` reaches `w` by a walk in `G.deleteEdges zF₀` whose
vertices and edges all belong to `M`. -/
theorem IsSigmaElementary.exists_walk_in_model {M : ZFSet.{u}}
    (hM : IsSigmaElementary paperSigma M)
    {G : Graph ZFSet.{u} ZFSet.{u}} {hG : IsSmallGraph G}
    (hzG : encodeGraph G hG ∈ M) {zS zF₀ w : ZFSet.{u}}
    (hzSM : zS ∈ M) (hzF₀M : zF₀ ∈ M) (hwM : w ∈ M)
    (hsV : ∀ s ∈ zS, s ∈ V(G))
    (hex : ∃ s ∈ zS, (G.deleteEdges (zF₀ : Set ZFSet.{u})).Reachable s w) :
    ∃ s ∈ zS, s ∈ M ∧ ∃ p : (G.deleteEdges (zF₀ : Set ZFSet.{u})).Walk s w,
      (∀ x ∈ p.support, x ∈ M) ∧ (∀ e ∈ p.edges, e ∈ M) := by
  obtain ⟨hzVM, hzLM⟩ := hM.mem_of_pair_mem (encodeGraph_def G hG ▸ hzG)
  obtain ⟨s₀, hs₀S, hreach₀⟩ := hex
  obtain ⟨_, ⟨p₀⟩⟩ := Graph.reachable_def.mp hreach₀
  have hseq₀ := isWalkSeq_encodeWalkSeq (hG := hG) (zR := encodeLinkSet G hG)
    (fun _ _ _ ↦ pair_mem_encodeLinkSet_iff) (hsV s₀ hs₀S) p₀ (walkAllSteps_link p₀)
  obtain ⟨s, hsS, hsM, k, _, seq, hseqM, hseq⟩ :=
    hM.reflect_reachWalkSeq hzVM hzSM hzLM hzF₀M hwM ⟨s₀, hs₀S, _, _, hseq₀⟩
  obtain ⟨p, _, hp_sup, hp_edg⟩ := exists_walk_of_isWalkSeq (P := (· ∈ M))
    (fun _ _ _ ↦ pair_mem_encodeLinkSet_iff)
    (fun hl ↦ hl)
    (fun m hex_m ↦ by
      obtain ⟨x, hxM, y, hyM, e, heM, hm⟩ := hM.reflect_walkStep hseqM hzLM hzF₀M
        (hM.natCast_toZFSet_mem m) (hM.natCast_toZFSet_mem (m + 1)) hex_m
      exact ⟨x, y, e, hxM, hyM, heM, hm⟩)
    hsM hseq
  exact ⟨s, hsS, hsM, p, hp_sup, hp_edg⟩

/-- For `encodeDigraph o hG ∈ M`, `zS ∈ M` (`zS ⊆ V(G)`), and `zF₀ ∈ M`, the set `zX'` of vertices
of `G` reachable from `zS` by oriented walks in `G.deleteEdges zF₀` belongs to `M`. -/
theorem IsSigmaElementary.exists_dirReachSet_mem {M : ZFSet.{u}}
    (hM : IsSigmaElementary paperSigma M) {G : Graph ZFSet.{u} ZFSet.{u}} {o : G.Orientation}
    {hG : IsSmallGraph G} (hzD : encodeDigraph o hG ∈ M) {zS zF₀ : ZFSet.{u}}
    (hzSM : zS ∈ M) (hzF₀M : zF₀ ∈ M) (hsV : ∀ s ∈ zS, s ∈ V(G)) :
    ∃ zX' ∈ M, ∀ w : ZFSet.{u}, w ∈ zX' ↔
      w ∈ V(G) ∧ ∃ s ∈ zS, ∃ p : (G.deleteEdges (zF₀ : Set ZFSet.{u})).Walk s w,
        p.FollowsOrientation (o.restrict Graph.deleteEdges_le) := by
  have hiff : ∀ w : ZFSet.{u}, IsDirReach (encodeDigraph o hG) zS zF₀ w ↔
      w ∈ V(G) ∧ ∃ s ∈ zS, ∃ p : (G.deleteEdges (zF₀ : Set ZFSet.{u})).Walk s w,
        p.FollowsOrientation (o.restrict Graph.deleteEdges_le) := by
    intro w
    rw [isDirReach_def]
    constructor
    · rintro ⟨zV, zL, zA, hzD_eq, s, hsS, k, seq, hseq⟩
      rw [encodeDigraph_def, encodeGraph_def] at hzD_eq
      obtain ⟨hVL, rfl⟩ := ZFSet.pair_inj.mp hzD_eq
      obtain ⟨rfl, rfl⟩ := ZFSet.pair_inj.mp hVL
      have hwV : w ∈ V(G) := by
        have hseq' := hseq
        rw [isWalkSeq_def] at hseq'
        exact mem_encodeVertexSet_iff.mp hseq'.2.2.1
      obtain ⟨p, hpR, _, _⟩ := exists_walk_of_isWalkSeq (P := fun _ ↦ True)
        (fun _ _ _ ↦ pair_mem_encodeArcSet_iff)
        (fun ⟨he, ht, hh⟩ ↦ ht ▸ hh ▸ o.isLink ⟨_, he⟩)
        (fun _ ⟨x, y, e, hm⟩ ↦ ⟨x, y, e, trivial, trivial, trivial, hm⟩)
        trivial hseq
      exact ⟨hwV, s, hsS, p, (walkAllSteps_arc_iff p).mp hpR⟩
    · rintro ⟨_, s, hsS, p, hp⟩
      refine ⟨encodeVertexSet G hG, encodeLinkSet G hG, encodeArcSet o hG,
        by rw [encodeDigraph_def, encodeGraph_def], s, hsS,
        ((p.length : Ordinal.{u}).toZFSet), encodeWalkSeq p, ?_⟩
      exact isWalkSeq_encodeWalkSeq (fun _ _ _ ↦ pair_mem_encodeArcSet_iff)
        (hsV s hsS) p ((walkAllSteps_arc_iff p).mpr hp)
  let zX'₀ : ZFSet.{u} :=
    (encodeVertexSet G hG).sep fun w ↦ IsDirReach (encodeDigraph o hG) zS zF₀ w
  obtain ⟨zX', hzX'M, h1, zV, zL, zA, hzD_eq, h2⟩ := hM.reflect_dirReachSet hzD hzSM hzF₀M
    ⟨zX'₀, fun _ hw ↦ (ZFSet.mem_sep.mp hw).2,
      encodeVertexSet G hG, encodeLinkSet G hG, encodeArcSet o hG,
      by rw [encodeDigraph_def, encodeGraph_def],
      fun _ hwV hr ↦ ZFSet.mem_sep.mpr ⟨hwV, hr⟩⟩
  rw [encodeDigraph_def, encodeGraph_def] at hzD_eq
  obtain ⟨hVL, _⟩ := ZFSet.pair_inj.mp hzD_eq
  obtain ⟨rfl, _⟩ := ZFSet.pair_inj.mp hVL
  refine ⟨zX', hzX'M, fun w ↦ ⟨fun hw ↦ (hiff w).mp (h1 w hw), fun hP ↦ ?_⟩⟩
  exact h2 w (mem_encodeVertexSet_iff.mpr hP.1) ((hiff w).mpr hP)

end WalkReflection

/-! ### Section 2: Countable Submodel Base Cases ($|M| = \aleph_0$) -/

section CountableBaseCases

/-- Countable submodel base case ($|M| = \aleph_0$) for cut-balanced digraphs: if `M` is a
countable `paperSigma`-elementary submodel containing the encoding of a cut-balanced small digraph
`(G, o)`, then the submodel digraph `D(M)` admits a partition of its edges into directed cycles. -/
theorem countable_base_case_dicycle {M : ZFSet.{u}}
    (hM : IsSigmaElementary paperSigma M) (hM_cnt : M.card = ℵ₀)
    {G : Graph ZFSet.{u} ZFSet.{u}} {o : G.Orientation} {hG : IsSmallGraph G}
    (hzD : encodeDigraph o hG ∈ M) (ho : IsCutBalanced o) :
    HasDicyclePartition
      (o.restrict (submodelGraph_le G (M : Set ZFSet.{u}) (M : Set ZFSet.{u}))) := by
  classical
  let G_M := submodelGraph G (M : Set ZFSet.{u}) (M : Set ZFSet.{u})
  let o_M := o.restrict (submodelGraph_le G (M : Set ZFSet.{u}) (M : Set ZFSet.{u}))
  obtain ⟨hzG, _⟩ := hM.mem_of_pair_mem (encodeDigraph_def o hG ▸ hzD)
  have hE_eq : E(G_M) = E(G) ∩ (M : Set ZFSet.{u}) :=
    edgeSet_submodelGraph_eq_of_encodeGraph_mem hM hzG
  have hM_card_coe : #(M : Set ZFSet.{u}) = ℵ₀ := by
    rw [mk_coe_zfset, hM_cnt, Cardinal.lift_aleph0]
  have hE_cnt : E(G_M).Countable := by
    rw [← Cardinal.le_aleph0_iff_set_countable, ← hM_card_coe]
    exact Cardinal.mk_le_mk_of_subset (hE_eq ▸ inter_subset_right)
  by_contra hnot_part
  have hnot_bal : ¬ IsCutBalanced o_M := fun hbal ↦
    hnot_part (hbal.hasDicyclePartition_of_countable hE_cnt)
  rw [isCutBalanced_iff] at hnot_bal
  push Not at hnot_bal
  obtain ⟨X, hover⟩ := hnot_bal
  rw [isOverloaded_iff] at hover
  have hin_le : #(inEdgeSet o_M X) ≤ ℵ₀ := by
    rw [← hM_card_coe]
    exact Cardinal.mk_le_mk_of_subset
      ((inEdgeSet_subset_edgeSet o_M X).trans (hE_eq ▸ inter_subset_right))
  have hout_fin : (outEdgeSet o_M X).Finite :=
    Cardinal.lt_aleph0_iff_finite.mp (hover.trans_le hin_le)
  let F₀ : Finset ZFSet.{u} := hout_fin.toFinset
  have hF₀_eq : (F₀ : Set ZFSet.{u}) = outEdgeSet o_M X := hout_fin.coe_toFinset
  have hF₀_card : (F₀.card : Cardinal.{u + 1}) < #(inEdgeSet o_M X) := by
    rwa [← mk_coe_finset_eq, hF₀_eq]
  have hI₀_ex : ∃ I₀ : Finset ZFSet.{u},
      (I₀ : Set ZFSet.{u}) ⊆ inEdgeSet o_M X ∧ I₀.card = F₀.card + 1 := by
    have hle_succ : ((F₀.card + 1 : ℕ) : Cardinal.{u + 1}) ≤ #(inEdgeSet o_M X) :=
      natCast_add_one_le_of_lt hF₀_card
    obtain ⟨s', hs'_sub, hs'_card⟩ := Cardinal.le_mk_iff_exists_subset.mp hle_succ
    have hs'_fin : s'.Finite :=
      Cardinal.lt_aleph0_iff_finite.mp (hs'_card ▸ Cardinal.natCast_lt_aleph0)
    refine ⟨hs'_fin.toFinset, by simpa using hs'_sub, ?_⟩
    have hcard_eq : (hs'_fin.toFinset.card : Cardinal.{u + 1}) =
        ((F₀.card + 1 : ℕ) : Cardinal.{u + 1}) := by
      rw [← mk_coe_finset_eq, hs'_fin.coe_toFinset, hs'_card]
    exact_mod_cast hcard_eq
  obtain ⟨I₀, hI₀_sub, hI₀_card⟩ := hI₀_ex
  have hF₀_sub_M : ∀ e ∈ F₀, e ∈ M := fun e he ↦
    (hE_eq ▸ outEdgeSet_subset_edgeSet o_M X (hF₀_eq ▸ Finset.mem_coe.mpr he)).2
  have hI₀_sub_M : ∀ e ∈ I₀, e ∈ M := fun e he ↦
    (hE_eq ▸ inEdgeSet_subset_edgeSet o_M X (hI₀_sub (Finset.mem_coe.mpr he))).2
  have hF₀_sub_EG : ∀ e ∈ F₀, e ∈ E(G) := fun e he ↦
    (hE_eq ▸ outEdgeSet_subset_edgeSet o_M X (hF₀_eq ▸ Finset.mem_coe.mpr he)).1
  have hI₀_sub_EG : ∀ e ∈ I₀, e ∈ E(G) := fun e he ↦
    (hE_eq ▸ inEdgeSet_subset_edgeSet o_M X (hI₀_sub (Finset.mem_coe.mpr he))).1
  let S : Finset ZFSet.{u} :=
    F₀.attach.image (fun e ↦ (o.tail ⟨e.1, hF₀_sub_EG e.1 e.2⟩ : ZFSet.{u})) ∪
      I₀.attach.image (fun e ↦ (o.head ⟨e.1, hI₀_sub_EG e.1 e.2⟩ : ZFSet.{u}))
  let zF₀ : ZFSet.{u} := encodeFinset F₀
  let zS : ZFSet.{u} := encodeFinset S
  have hS_sub_X : ∀ s ∈ S, s ∈ X := by
    intro s hs
    simp only [S, Finset.mem_union, Finset.mem_image, Finset.mem_attach, true_and,
      Subtype.exists] at hs
    rcases hs with ⟨e, heF₀, rfl⟩ | ⟨e, heI₀, rfl⟩
    · obtain ⟨heGM, htX, _⟩ := mem_outEdgeSet_iff.mp (hF₀_eq ▸ Finset.mem_coe.mpr heF₀)
      simpa [o_M] using htX
    · obtain ⟨heGM, _, hhX⟩ := mem_inEdgeSet_iff.mp (hI₀_sub (Finset.mem_coe.mpr heI₀))
      simpa [o_M] using hhX
  have hS_sub_M : ∀ s ∈ S, s ∈ M := by
    intro s hs
    simp only [S, Finset.mem_union, Finset.mem_image, Finset.mem_attach, true_and,
      Subtype.exists] at hs
    rcases hs with ⟨e, heF₀, rfl⟩ | ⟨e, heI₀, rfl⟩
    · exact (hM.tail_head_mem_of_encodeDigraph_mem hzD
        (hF₀_sub_EG e heF₀) (hF₀_sub_M e heF₀)).1
    · exact (hM.tail_head_mem_of_encodeDigraph_mem hzD
        (hI₀_sub_EG e heI₀) (hI₀_sub_M e heI₀)).2
  have hsV : ∀ s ∈ zS, s ∈ V(G) := by
    intro s hs
    have hsS : s ∈ S := mem_encodeFinset_iff.mp hs
    simp only [S, Finset.mem_union, Finset.mem_image, Finset.mem_attach, true_and,
      Subtype.exists] at hsS
    rcases hsS with ⟨e, heF₀, rfl⟩ | ⟨e, heI₀, rfl⟩
    · exact (o.tail ⟨e, hF₀_sub_EG e heF₀⟩).2
    · exact (o.head ⟨e, hI₀_sub_EG e heI₀⟩).2
  have hzF₀M : zF₀ ∈ M := hM.finset_mem F₀ hF₀_sub_M
  have hzSM : zS ∈ M := hM.finset_mem S hS_sub_M
  obtain ⟨zX', _, hzX'⟩ := hM.exists_dirReachSet_mem hzD hzSM hzF₀M hsV
  have hzF₀_set_eq : (zF₀ : Set ZFSet.{u}) = (F₀ : Set ZFSet.{u}) :=
    Set.ext fun _ ↦ mem_encodeFinset_iff
  have hout_zX'_sub : outEdgeSet o (zX' : Set ZFSet.{u}) ⊆ (F₀ : Set ZFSet.{u}) := by
    intro e he
    obtain ⟨heG, htX', hhX'⟩ := mem_outEdgeSet_iff.mp he
    by_contra heF₀
    have he_zF₀ : e ∉ (zF₀ : Set ZFSet.{u}) := hzF₀_set_eq ▸ heF₀
    obtain ⟨_, s, hsS, p, hp⟩ := (hzX' _).mp htX'
    have hlink : (G.deleteEdges (zF₀ : Set ZFSet.{u})).IsLink e
        (o.tail ⟨e, heG⟩) (o.head ⟨e, heG⟩) := by
      rw [Graph.deleteEdges_isLink]
      exact ⟨o.isLink ⟨e, heG⟩, he_zF₀⟩
    let hp' : (G.deleteEdges (zF₀ : Set ZFSet.{u})).Walk s (o.head ⟨e, heG⟩) :=
      p.append (.cons e hlink .nil)
    have hp'_fo : hp'.FollowsOrientation (o.restrict Graph.deleteEdges_le) := by
      rw [Graph.Walk.followsOrientation_append]
      refine ⟨hp, (Graph.Walk.followsOrientation_cons hlink .nil).mpr ⟨?_, ?_, ?_⟩⟩
      · simp
      · simp
      · exact Graph.Walk.followsOrientation_nil _
    exact hhX' ((hzX' _).mpr ⟨(o.head ⟨e, heG⟩).2, s, hsS, hp', hp'_fo⟩)
  have hin_zX'_sup : (I₀ : Set ZFSet.{u}) ⊆ inEdgeSet o (zX' : Set ZFSet.{u}) := by
    intro e heI₀
    have heI₀' : e ∈ I₀ := Finset.mem_coe.mp heI₀
    have heG : e ∈ E(G) := hI₀_sub_EG e heI₀'
    have heM : e ∈ M := hI₀_sub_M e heI₀'
    obtain ⟨heGM, ht_not_X, _⟩ := mem_inEdgeSet_iff.mp (hI₀_sub heI₀)
    have hhS : (o.head ⟨e, heG⟩ : ZFSet.{u}) ∈ S := by
      simp only [S, Finset.mem_union, Finset.mem_image, Finset.mem_attach, true_and,
        Subtype.exists]
      exact .inr ⟨e, heI₀', rfl⟩
    have hh_zX' : (o.head ⟨e, heG⟩ : ZFSet.{u}) ∈ (zX' : Set ZFSet.{u}) :=
      (hzX' _).mpr ⟨(o.head ⟨e, heG⟩).2, (o.head ⟨e, heG⟩ : ZFSet.{u}),
        mem_encodeFinset_iff.mpr hhS, .nil, Graph.Walk.followsOrientation_nil _⟩
    have ht_not_zX' : (o.tail ⟨e, heG⟩ : ZFSet.{u}) ∉ (zX' : Set ZFSet.{u}) := by
      intro ht_zX'
      obtain ⟨_, hex_reach⟩ := (hzX' _).mp ht_zX'
      have htM : (o.tail ⟨e, heG⟩ : ZFSet.{u}) ∈ M :=
        (hM.tail_head_mem_of_encodeDigraph_mem hzD heG heM).1
      obtain ⟨s, hs_zS, _, p, hp_fo, hp_sup, hp_edg⟩ :=
        hM.exists_directedWalk_in_model hzD hzSM hzF₀M htM hsV hex_reach
      have hsX : s ∈ X := hS_sub_X s (mem_encodeFinset_iff.mp hs_zS)
      have hend_X : ∀ {a b : ZFSet.{u}} (q : (G.deleteEdges (zF₀ : Set ZFSet.{u})).Walk a b),
          q.FollowsOrientation (o.restrict Graph.deleteEdges_le) →
          (∀ v ∈ q.support, v ∈ M) → (∀ f ∈ q.edges, f ∈ M) → a ∈ X → b ∈ X := by
        intro a b q
        induction q with
        | nil => exact fun _ _ _ ha ↦ ha
        | @cons a c b f h q ih =>
          intro hq_fo hq_sup hq_edg haX
          obtain ⟨htf, hhf, hq'_fo⟩ := (Graph.Walk.followsOrientation_cons h q).mp hq_fo
          rw [Graph.Orientation.coe_restrict_tail] at htf
          rw [Graph.Orientation.coe_restrict_head] at hhf
          have hlf := h
          rw [Graph.deleteEdges_isLink] at hlf
          have hfM : f ∈ M := hq_edg f (by simp)
          have hfGM : f ∈ E(G_M) := hE_eq.symm ▸ ⟨hlf.1.edge_mem, hfM⟩
          have hf_not_out : f ∉ outEdgeSet o_M X := by
            rw [← hF₀_eq, ← hzF₀_set_eq]
            exact hlf.2
          have hcX : c ∈ X := by
            by_contra hc_not_X
            refine hf_not_out (mem_outEdgeSet_iff.mpr ⟨hfGM, ?_, ?_⟩)
            · simpa [o_M, htf] using haX
            · simpa [o_M, hhf] using hc_not_X
          exact ih hq'_fo (fun v hv ↦ hq_sup v (by simp [hv]))
            (fun g hg ↦ hq_edg g (by simp [hg])) hcX
      exact ht_not_X (by simpa [o_M] using hend_X p hp_fo hp_sup hp_edg hsX)
    exact mem_inEdgeSet_iff.mpr ⟨heG, ht_not_zX', hh_zX'⟩
  have hout_le : #(outEdgeSet o (zX' : Set ZFSet.{u})) ≤ (F₀.card : Cardinal.{u + 1}) := by
    rw [← mk_coe_finset_eq]
    exact Cardinal.mk_le_mk_of_subset hout_zX'_sub
  have hin_ge : ((F₀.card + 1 : ℕ) : Cardinal.{u + 1}) ≤
      #(inEdgeSet o (zX' : Set ZFSet.{u})) := by
    rw [← hI₀_card, ← mk_coe_finset_eq]
    exact Cardinal.mk_le_mk_of_subset hin_zX'_sup
  have hover_zX' : #(outEdgeSet o (zX' : Set ZFSet.{u})) <
      #(inEdgeSet o (zX' : Set ZFSet.{u})) :=
    hout_le.trans_lt (lt_of_lt_of_le (by exact_mod_cast Nat.lt_succ_self F₀.card) hin_ge)
  exact (isCutBalanced_iff.mp ho) (zX' : Set ZFSet.{u}) (isOverloaded_iff.mpr hover_zX')

private lemma reachable_submodelGraph_deleteEdges_of_walk {M : ZFSet.{u}}
    {G : Graph ZFSet.{u} ZFSet.{u}} {F : Set ZFSet.{u}} {zF₀ : ZFSet.{u}}
    (hzF₀ : (zF₀ : Set ZFSet.{u}) = F) {a b : ZFSet.{u}}
    (p : (G.deleteEdges (zF₀ : Set ZFSet.{u})).Walk a b) (haV : a ∈ V(G))
    (hp_sup : ∀ v ∈ p.support, v ∈ M) (hp_edg : ∀ e ∈ p.edges, e ∈ M) :
    ((submodelGraph G (M : Set ZFSet.{u}) (M : Set ZFSet.{u})).deleteEdges F).Reachable a b := by
  induction p with
  | @nil z =>
    have hzM : z ∈ M := hp_sup z (by simp)
    exact Graph.Reachable.refl (by simp [haV, hzM])
  | @cons a c b e h q ih =>
    have h' := h
    rw [Graph.deleteEdges_isLink] at h'
    have heM : e ∈ M := hp_edg e (by simp)
    have haM : a ∈ M := hp_sup a (by simp)
    have hcM : c ∈ M := hp_sup c (by simp)
    have hl_sub :
        ((submodelGraph G (M : Set ZFSet.{u}) (M : Set ZFSet.{u})).deleteEdges F).IsLink e a c := by
      rw [Graph.deleteEdges_isLink, submodelGraph_isLink]
      exact ⟨⟨heM, haM, hcM, h'.1⟩, hzF₀ ▸ h'.2⟩
    exact hl_sub.reachable.trans (ih h'.1.right_mem
      (fun v hv ↦ hp_sup v (by simp [hv])) (fun f hf ↦ hp_edg f (by simp [hf])))

/-- Countable submodel base case ($|M| = \aleph_0$) for undirected cycle partitions: if `M` is a
countable `paperSigma`-elementary submodel containing the encoding of a small multigraph `G` whose
cuts are all even or infinite, then `G(M)` admits a partition of its edges into cycles. -/
theorem countable_base_case_cycle {M : ZFSet.{u}}
    (hM : IsSigmaElementary paperSigma M) (hM_cnt : M.card = ℵ₀)
    {G : Graph ZFSet.{u} ZFSet.{u}} {hG : IsSmallGraph G}
    (hzG : encodeGraph G hG ∈ M) (hG_even : IsCutEvenOrInfinite G) :
    HasCyclePartition (submodelGraph G (M : Set ZFSet.{u}) (M : Set ZFSet.{u})) := by
  classical
  let G_M := submodelGraph G (M : Set ZFSet.{u}) (M : Set ZFSet.{u})
  have hE_eq : E(G_M) = E(G) ∩ (M : Set ZFSet.{u}) :=
    edgeSet_submodelGraph_eq_of_encodeGraph_mem hM hzG
  have hM_card_coe : #(M : Set ZFSet.{u}) = ℵ₀ := by
    rw [mk_coe_zfset, hM_cnt, Cardinal.lift_aleph0]
  have hE_cnt : E(G_M).Countable := by
    rw [← Cardinal.le_aleph0_iff_set_countable, ← hM_card_coe]
    exact Cardinal.mk_le_mk_of_subset (hE_eq ▸ inter_subset_right)
  by_contra hnot_part
  have hnot_even : ¬ IsCutEvenOrInfinite G_M := fun hev ↦
    hnot_part (hev.hasCyclePartition_of_countable hE_cnt)
  obtain ⟨Z, X, Y, hZ_comp, _, hZ_cut, hdisj, hXY, _, _, hfin_F, hodd_F⟩ :=
    exists_component_partition_odd_edgeCut_of_not_isCutEvenOrInfinite hnot_even
  have hZV : Z ⊆ V(G_M) := hZ_comp.le.vertexSet_mono
  let F : Set ZFSet.{u} := G_M.edgeCut X
  let F₀ : Finset ZFSet.{u} := hfin_F.toFinset
  let zF₀ : ZFSet.{u} := encodeFinset F₀
  have hzF₀_set_eq : (zF₀ : Set ZFSet.{u}) = F :=
    Set.ext fun _ ↦ mem_encodeFinset_iff.trans hfin_F.mem_toFinset
  have hzF₀M : zF₀ ∈ M := hM.finset_mem F₀ fun e he ↦
    (hE_eq ▸ G_M.edgeCut_subset_edgeSet (hfin_F.mem_toFinset.mp he)).2
  have hsep_XY : ∀ x ∈ X, ∀ y ∈ Y, ¬ (G.deleteEdges F).Reachable x y := by
    intro x hxX y hyY hreach
    have hxVM : x ∈ V(G) ∧ x ∈ M := by simpa [G_M] using hZV (hXY ▸ Or.inl hxX)
    have hyVM : y ∈ V(G) ∧ y ∈ M := by simpa [G_M] using hZV (hXY ▸ Or.inr hyY)
    let zS : ZFSet.{u} := ({x, x} : ZFSet.{u})
    have hzSM : zS ∈ M := hM.upair_mem hxVM.2 hxVM.2
    have hsV : ∀ s ∈ zS, s ∈ V(G) := fun s hs ↦ by
      have hsx : s = x := by simpa [zS] using hs
      exact hsx ▸ hxVM.1
    obtain ⟨s, hs_zS, _, p, hp_sup, hp_edg⟩ :=
      hM.exists_walk_in_model hzG hzSM hzF₀M hyVM.2 hsV
        ⟨x, by simp [zS], hzF₀_set_eq.symm ▸ hreach⟩
    have hsx : s = x := by simpa [zS] using hs_zS
    rcases hsx.symm with rfl
    have hreach_M := reachable_submodelGraph_deleteEdges_of_walk hzF₀_set_eq p
      hxVM.1 hp_sup hp_edg
    exact G_M.not_reachable_deleteEdges_edgeCut hxX (disjoint_right.mp hdisj hyY) hreach_M
  let X' : Set ZFSet.{u} := {v ∈ V(G) | ∃ x ∈ X, (G.deleteEdges F).Reachable x v}
  have hX_sub_X' : X ⊆ X' := fun x hxX ↦ by
    have hxV : x ∈ V(G) := (by simpa [G_M] using hZV (hXY ▸ Or.inl hxX) : x ∈ V(G) ∧ _).1
    exact ⟨hxV, x, hxX, Graph.Reachable.refl (by simpa using hxV)⟩
  have hdisj_X'Y : Disjoint X' Y :=
    disjoint_left.mpr fun v ⟨_, x, hxX, hxv⟩ hyY ↦ hsep_XY x hxX v hyY hxv
  have hcut_eq : G.edgeCut X' = F := by
    ext e
    refine ⟨fun he ↦ ?_, fun heF ↦ ?_⟩
    · obtain ⟨u, w, hl, huX', hwX'⟩ := Graph.mem_edgeCut_iff.mp he
      by_contra heF
      obtain ⟨_, x, hxX, hxu⟩ := huX'
      have hlF : (G.deleteEdges F).IsLink e u w := by
        rw [Graph.deleteEdges_isLink]
        exact ⟨hl, heF⟩
      exact hwX' ⟨hl.right_mem, x, hxX, hxu.trans hlF.reachable⟩
    · obtain ⟨u, w, hl_M, huX, hwX⟩ := Graph.mem_edgeCut_iff.mp heF
      have hl : G.IsLink e u w := (submodelGraph_isLink _ _ _ _ _ _).mp hl_M |>.2.2.2
      have hwZ : w ∈ Z :=
        hl_M.reachable.mem_of_edgeCut_eq_empty hZ_cut (hXY ▸ Or.inl huX)
      have hwY : w ∈ Y := (hXY ▸ hwZ).resolve_left hwX
      exact Graph.mem_edgeCut_iff.mpr
        ⟨u, w, hl, hX_sub_X' huX, disjoint_right.mp hdisj_X'Y hwY⟩
  rcases isCutEvenOrInfinite_iff.mp hG_even X' with ⟨_, heven⟩ | hinf
  · rw [hcut_eq] at heven
    exact (Nat.not_even_iff_odd.mpr hodd_F) heven
  · exact hinf (hcut_eq ▸ hfin_F)

end CountableBaseCases

end Papers.arxiv_1704_08830
