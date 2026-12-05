module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Moses Ganardi, Markus Lohrey, "A universal
   tree balancing theorem", arXiv:1704.08705, https://arxiv.org/abs/1704.08705. Original paper
   copyright (c) 2017 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1704_08705.ECFollow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Dag Unfolding and Circuit Unfolding (Lemmas 3.3–3.4)

Formalizes dag unfolding from EC-representation to ancestor representation (Lemma 3.3, `lem:unfold`:
`KOrderedGraph.unfoldTree`, `unfoldInterp`, `unfoldInterp_map`, `unfold_fomComputable`) and
copy-free circuit unfolding to equivalent parenthesized terms (Lemma 3.4, `lem:circuit-unfold`:
`SortedCircuit.toECOrderedStruct`, `SortedCircuit.toSortedTerm`, `SortedCircuit.eval_toSortedTerm`,
`SortedCircuit.circuit_unfold_fomComputable`) of `arXiv:1704.08705`.
-/

public section

namespace Papers.arxiv_1704_08705

open FirstOrder Language Structure
open Cslib.Logic.FO.Ordered (lexEquiv lexRank lexRank_apply lexRank_lt)
open Cslib.Logic.WordMSO (wordLanguage)

/-! ### Lemma 3.3 (`lem:unfold`): Unfolding a logarithmic-depth dag from EC-rep to ancestor rep -/

section DagUnfold

namespace KOrderedGraph

variable {k n : ℕ} {A : Type*}

/-- Bound on `addrCode k ρ` for any valid path `ρ` in an acyclic `k`-ordered graph. -/
theorem addrCode_lt_unfoldBound (G : KOrderedGraph k A n) (hG : G.IsAcyclic)
    {v₀ : Fin n} {ρ : List (Fin k)} (h : (G.follow v₀ ρ).isSome) :
    addrCode k ρ < 2 ^ (G.dagDepth hG * bitWidth k + 1) := by
  by_cases hρ : ρ = []
  · subst hρ; simp
  · obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp h
    have hlen := G.length_le_dagDepth_of_follow hG hw
    exact lt_of_lt_of_le (addrCode_bounds hρ).2
      (Nat.pow_le_pow_right (by decide) (Nat.add_le_add_right (Nat.mul_le_mul_right _ hlen) 1))

/-- Finite set of `addrCode`s of all valid paths starting from `v₀` in an acyclic `k`-ordered
graph `G`. -/
@[expose] noncomputable def unfoldCodes (G : KOrderedGraph k A n) (hG : G.IsAcyclic) (v₀ : Fin n) :
    Finset (Fin (2 ^ (G.dagDepth hG * bitWidth k + 1))) := by
  classical
  exact Finset.univ.filter fun c =>
    ∃ ρ : List (Fin k), addrCode k ρ = c.val ∧ (G.follow v₀ ρ).isSome

theorem unfoldCodes_card_pos (G : KOrderedGraph k A n) (hG : G.IsAcyclic) (v₀ : Fin n) :
    0 < (G.unfoldCodes hG v₀).card := by
  classical
  refine Finset.card_pos.mpr ⟨⟨0, Nat.pow_pos (by decide)⟩, ?_⟩
  simp only [unfoldCodes, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨[], rfl, by simp⟩

/-- Number of nodes in `unfold(G, v₀)`. -/
@[expose] noncomputable def unfoldSize (G : KOrderedGraph k A n) (hG : G.IsAcyclic) (v₀ : Fin n) :
    ℕ :=
  (G.unfoldCodes hG v₀).card

/-- The unique valid path `ρ` corresponding to node `u` of `unfold(G, v₀)` (ordered by increasing
`addrCode k ρ`). -/
noncomputable def unfoldPath (G : KOrderedGraph k A n) (hG : G.IsAcyclic) (v₀ : Fin n)
    (u : Fin (G.unfoldSize hG v₀)) : List (Fin k) :=
  let c := (G.unfoldCodes hG v₀).orderEmbOfFin rfl u
  have hc : ∃ ρ : List (Fin k), addrCode k ρ = c.val ∧ (G.follow v₀ ρ).isSome := by
    classical
    exact (Finset.mem_filter.mp (Finset.orderEmbOfFin_mem _ rfl u)).2
  Classical.choose hc

theorem unfoldPath_spec (G : KOrderedGraph k A n) (hG : G.IsAcyclic) (v₀ : Fin n)
    (u : Fin (G.unfoldSize hG v₀)) :
    addrCode k (G.unfoldPath hG v₀ u) = ((G.unfoldCodes hG v₀).orderEmbOfFin rfl u).val ∧
      (G.follow v₀ (G.unfoldPath hG v₀ u)).isSome := by
  classical
  exact Classical.choose_spec (Finset.mem_filter.mp (Finset.orderEmbOfFin_mem _ rfl u)).2

theorem unfoldPath_code_strictMono (G : KOrderedGraph k A n) (hG : G.IsAcyclic) (v₀ : Fin n) :
    StrictMono (fun u : Fin (G.unfoldSize hG v₀) => addrCode k (G.unfoldPath hG v₀ u)) := by
  intro u v huv
  dsimp only
  rw [(G.unfoldPath_spec hG v₀ u).1, (G.unfoldPath_spec hG v₀ v).1]
  exact Fin.lt_def.mp (((G.unfoldCodes hG v₀).orderEmbOfFin rfl).strictMono huv)

theorem unfoldPath_injective (G : KOrderedGraph k A n) (hG : G.IsAcyclic) (v₀ : Fin n) :
    Function.Injective (G.unfoldPath hG v₀) :=
  fun _ _ h => (G.unfoldPath_code_strictMono hG v₀).injective (congrArg (addrCode k) h)

theorem exists_unfoldPath_eq (G : KOrderedGraph k A n) (hG : G.IsAcyclic) (v₀ : Fin n)
    {ρ : List (Fin k)} (h : (G.follow v₀ ρ).isSome) :
    ∃ u : Fin (G.unfoldSize hG v₀), G.unfoldPath hG v₀ u = ρ := by
  classical
  let c : Fin (2 ^ (G.dagDepth hG * bitWidth k + 1)) :=
    ⟨addrCode k ρ, G.addrCode_lt_unfoldBound hG h⟩
  have hmem : c ∈ (G.unfoldCodes hG v₀ : Set _) :=
    Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨ρ, rfl, h⟩⟩)
  rw [← Finset.range_orderEmbOfFin (G.unfoldCodes hG v₀) rfl] at hmem
  obtain ⟨u, hu⟩ := Set.mem_range.mp hmem
  refine ⟨u, addrCode_injective k ?_⟩
  rw [(G.unfoldPath_spec hG v₀ u).1, hu]

theorem unfoldPath_zero (G : KOrderedGraph k A n) (hG : G.IsAcyclic) (v₀ : Fin n) :
    G.unfoldPath hG v₀ ⟨0, G.unfoldCodes_card_pos hG v₀⟩ = [] := by
  obtain ⟨u, hu⟩ := G.exists_unfoldPath_eq hG v₀ (ρ := []) (by simp)
  have hu0 : u = ⟨0, G.unfoldCodes_card_pos hG v₀⟩ := by
    by_contra hne
    have hlt : (⟨0, G.unfoldCodes_card_pos hG v₀⟩ : Fin (G.unfoldSize hG v₀)) < u := by
      have : 0 < u.val := Nat.pos_of_ne_zero (fun h => hne (Fin.ext h)); exact this
    have hlt' : addrCode k (G.unfoldPath hG v₀ ⟨0, G.unfoldCodes_card_pos hG v₀⟩) <
        addrCode k (G.unfoldPath hG v₀ u) := G.unfoldPath_code_strictMono hG v₀ hlt
    rw [hu, addrCode_nil] at hlt'; omega
  rwa [← hu0]

/-- Endpoint node `ρ(v₀)` in `G` of an unfolding node `u`. -/
noncomputable def unfoldEnd (G : KOrderedGraph k A n) (hG : G.IsAcyclic) (v₀ : Fin n)
    (u : Fin (G.unfoldSize hG v₀)) : Fin n :=
  (G.follow v₀ (G.unfoldPath hG v₀ u)).get (G.unfoldPath_spec hG v₀ u).2

theorem follow_unfoldPath (G : KOrderedGraph k A n) (hG : G.IsAcyclic) (v₀ : Fin n)
    (u : Fin (G.unfoldSize hG v₀)) :
    G.follow v₀ (G.unfoldPath hG v₀ u) = some (G.unfoldEnd hG v₀ u) :=
  (Option.some_get _).symm

private noncomputable def unfoldSucc (G : KOrderedGraph k A n) (hG : G.IsAcyclic) (v₀ : Fin n)
    (u : Fin (G.unfoldSize hG v₀)) (i : Fin k) : Option (Fin (G.unfoldSize hG v₀)) := by
  classical
  exact if h : (G.follow v₀ (G.unfoldPath hG v₀ u ++ [i])).isSome then
    some (Classical.choose (G.exists_unfoldPath_eq hG v₀ h))
  else none

private theorem unfoldSucc_eq_some_iff (G : KOrderedGraph k A n) (hG : G.IsAcyclic) (v₀ : Fin n)
    (u v : Fin (G.unfoldSize hG v₀)) (i : Fin k) :
    G.unfoldSucc hG v₀ u i = some v ↔ G.unfoldPath hG v₀ v = G.unfoldPath hG v₀ u ++ [i] := by
  classical
  unfold unfoldSucc
  constructor
  · intro h; split_ifs at h with hs
    · injection h with hv; subst hv
      exact Classical.choose_spec (G.exists_unfoldPath_eq hG v₀ hs)
  · intro h
    have hs : (G.follow v₀ (G.unfoldPath hG v₀ u ++ [i])).isSome :=
      h ▸ (G.unfoldPath_spec hG v₀ v).2
    simp only [hs, ↓reduceDIte, Option.some.injEq]
    exact G.unfoldPath_injective hG v₀
      ((Classical.choose_spec (G.exists_unfoldPath_eq hG v₀ hs)).trans h.symm)

/-- Canonical unfolding tree `unfold(G, v₀)` as a `KOrderedTree k A (G.unfoldSize hG v₀)` whose
nodes are all valid paths from `v₀` ordered by increasing `addrCode`. -/
noncomputable def unfoldTree (G : KOrderedGraph k A n) (hG : G.IsAcyclic) (v₀ : Fin n) :
    KOrderedTree k A (G.unfoldSize hG v₀) where
  size_pos := G.unfoldCodes_card_pos hG v₀
  succ := G.unfoldSucc hG v₀
  label u a := G.label (G.unfoldEnd hG v₀ u) a
  root := ⟨0, G.unfoldCodes_card_pos hG v₀⟩
  acyclic := by
    have hlen_lt : ∀ u v, (∃ i, G.unfoldSucc hG v₀ u i = some v) →
        (G.unfoldPath hG v₀ u).length < (G.unfoldPath hG v₀ v).length := by
      rintro u v ⟨i, hi⟩
      rw [(G.unfoldSucc_eq_some_iff hG v₀ u v i).mp hi, List.length_append, List.length_singleton]
      omega
    intro u htr
    have hlt : ∀ a b, Relation.TransGen (fun x y => ∃ i, G.unfoldSucc hG v₀ x i = some y) a b →
        (G.unfoldPath hG v₀ a).length < (G.unfoldPath hG v₀ b).length := by
      intro a b h
      induction h with
      | single h => exact hlen_lt _ _ h
      | tail _ h ih => exact lt_trans ih (hlen_lt _ _ h)
    exact Nat.lt_irrefl _ (hlt u u htr)
  edge_disjoint := by
    intro u i j v hi hj
    have h1 := (G.unfoldSucc_eq_some_iff hG v₀ u v i).mp hi
    have h2 := (G.unfoldSucc_eq_some_iff hG v₀ u v j).mp hj
    have := List.append_cancel_left (h1.symm.trans h2)
    injection this
  root_no_parent := by
    intro u i h
    have hp := (G.unfoldSucc_eq_some_iff hG v₀ u _ i).mp h
    rw [G.unfoldPath_zero hG v₀] at hp
    have := congrArg List.length hp; simp at this
  unique_parent := by
    intro v hne
    have hp_ne : G.unfoldPath hG v₀ v ≠ [] := fun h =>
      hne (G.unfoldPath_injective hG v₀ (h.trans (G.unfoldPath_zero hG v₀).symm))
    let pre := (G.unfoldPath hG v₀ v).dropLast
    let d := (G.unfoldPath hG v₀ v).getLast hp_ne
    have hpd : G.unfoldPath hG v₀ v = pre ++ [d] := (List.dropLast_append_getLast hp_ne).symm
    have hpre_some : (G.follow v₀ pre).isSome := by
      have hv := (G.unfoldPath_spec hG v₀ v).2
      rw [hpd, KOrderedGraph.follow_append] at hv
      cases hf : G.follow v₀ pre with
      | none => simp [hf] at hv
      | some _ => simp
    obtain ⟨u, hu⟩ := G.exists_unfoldPath_eq hG v₀ hpre_some
    refine ⟨u, ⟨d, (G.unfoldSucc_eq_some_iff hG v₀ u v d).mpr (by rw [hu, hpd])⟩, ?_⟩
    rintro u' ⟨d', hd'⟩
    have hp' := (G.unfoldSucc_eq_some_iff hG v₀ u' v d').mp hd'
    rw [hpd] at hp'
    have hpre_eq : G.unfoldPath hG v₀ u' = pre := (List.append_inj_left' hp'.symm rfl)
    exact G.unfoldPath_injective hG v₀ (hpre_eq.trans hu.symm)

theorem unfoldTree_succ_iff (G : KOrderedGraph k A n) (hG : G.IsAcyclic) (v₀ : Fin n)
    (u v : Fin (G.unfoldSize hG v₀)) (i : Fin k) :
    (G.unfoldTree hG v₀).succ u i = some v ↔
      G.unfoldPath hG v₀ v = G.unfoldPath hG v₀ u ++ [i] :=
  G.unfoldSucc_eq_some_iff hG v₀ u v i

theorem unfoldTree_label_iff (G : KOrderedGraph k A n) (hG : G.IsAcyclic) (v₀ : Fin n)
    (u : Fin (G.unfoldSize hG v₀)) (a : A) :
    (G.unfoldTree hG v₀).label u a ↔ G.label (G.unfoldEnd hG v₀ u) a := Iff.rfl

theorem unfoldTree_anc_iff (G : KOrderedGraph k A n) (hG : G.IsAcyclic) (v₀ : Fin n)
    (u v : Fin (G.unfoldSize hG v₀)) :
    (G.unfoldTree hG v₀).Anc u v ↔ G.unfoldPath hG v₀ u <+: G.unfoldPath hG v₀ v := by
  constructor
  · intro h
    induction h with
    | refl => exact List.prefix_rfl
    | tail _ hst ih =>
        obtain ⟨i, hi⟩ := hst
        rw [(G.unfoldTree_succ_iff hG v₀ _ _ i).mp hi]
        exact ih.trans (List.prefix_append _ _)
  · intro ⟨rest, hrest⟩
    induction rest using List.reverseRecOn generalizing v with
    | nil =>
        simp only [List.append_nil] at hrest
        rw [G.unfoldPath_injective hG v₀ hrest]; exact Relation.ReflTransGen.refl
    | append_singleton pre d ih =>
        have hpre_some : (G.follow v₀ (G.unfoldPath hG v₀ u ++ pre)).isSome := by
          have hv := (G.unfoldPath_spec hG v₀ v).2
          rw [← hrest, ← List.append_assoc, KOrderedGraph.follow_append] at hv
          cases hf : G.follow v₀ (G.unfoldPath hG v₀ u ++ pre) with
          | none => simp [hf] at hv
          | some _ => simp
        obtain ⟨w, hw⟩ := G.exists_unfoldPath_eq hG v₀ hpre_some
        have hedge : (G.unfoldTree hG v₀).Edge w v :=
          ⟨d, (G.unfoldTree_succ_iff hG v₀ w v d).mpr (by rw [hw, ← hrest, List.append_assoc])⟩
        exact Relation.ReflTransGen.tail (ih w hw.symm) hedge

theorem withMarked_follow (G : KOrderedGraph k A n) (v₀ u : Fin n) (ρ : List (Fin k)) :
    (G.withMarked v₀).follow u ρ = G.follow u ρ := by
  induction ρ generalizing u with
  | nil => rfl
  | cons d rest ih =>
      simp only [KOrderedGraph.follow_cons, KOrderedGraph.withMarked_succ]
      cases G.succ u d with
      | none => rfl
      | some w => exact ih w

theorem withMarked_dagDepth (G : KOrderedGraph k A n) (hG : G.IsAcyclic) (v₀ : Fin n) :
    (G.withMarked v₀).dagDepth hG = G.dagDepth hG := by
  let hG' : (G.withMarked v₀).IsAcyclic := hG
  have hnd : ∀ u, (G.withMarked v₀).nodeDepth hG' u = G.nodeDepth hG u := by
    intro u
    induction u using (G.isAcyclic_iff_wf.mp hG).induction with
    | h u ih =>
        rw [KOrderedGraph.nodeDepth_eq (G.withMarked v₀) hG' u, KOrderedGraph.nodeDepth_eq G hG u]
        congr 1; funext i
        change (match G.succ u i with
          | none => 0
          | some w => 1 + (G.withMarked v₀).nodeDepth hG' w) =
          match G.succ u i with | none => 0 | some w => 1 + G.nodeDepth hG w
        cases hs : G.succ u i with
        | none => rfl
        | some w => dsimp only; rw [ih w ⟨i, hs⟩]
  rw [KOrderedGraph.dagDepth_eq_sup (G.withMarked v₀) hG', KOrderedGraph.dagDepth_eq_sup G hG]
  congr 1; funext u; exact hnd u

end KOrderedGraph

/-- `D`-dimensional (`D = addrTupleDim k c d`) FOM interpretation mapping a pointed `k`-ordered
dag `(G, v₀)` of depth `≤ c * log₂ n + d` in EC-representation to `(unfold(G, v₀))` in ancestor
representation (Lemma 3.3). -/
noncomputable def unfoldInterp (k : ℕ) (A : Type*) (c d : ℕ) :
    FOMInterp (ecLanguage k (Option A)) (treeAncLanguage k A) (addrTupleDim k c d) where
  domain :=
    FOMFormula.ex (FOMFormula.ex (FOMFormula.and
      (FOMFormula.inputRel (L := ecLanguage k (Option A)) (ECRel.label none) fun _ => some none)
      (ecFollowTupleFOM k (addrTupleDim k c d) (ecStepBudget k c d) (some none) none
        (fun i => some (some i)))))
  rel {r} R := match r, R with
    | _, .edge i =>
        FOMFormula.exs (addrTupleDim k c d) (FOMFormula.exs (addrTupleDim k c d) (FOMFormula.and
          (isValidTupleAddrWithHighL k (addrTupleDim k c d)
            (fun j => .inl (.inl (0, j))) (fun j => .inl (.inr j)))
          (FOMFormula.and
            (isValidTupleAddrWithHighL k (addrTupleDim k c d)
              (fun j => .inl (.inl (1, j))) Sum.inr)
            (tupleAddrIsChildL k (addrTupleDim k c d) i
              (fun j => .inl (.inl (0, j))) (fun j => .inl (.inr j))
              (fun j => .inl (.inl (1, j))) Sum.inr))))
    | _, .label a =>
        FOMFormula.ex (FOMFormula.ex (FOMFormula.and
          (FOMFormula.inputRel (L := ecLanguage k (Option A)) (ECRel.label none) fun _ => some none)
          (FOMFormula.and
            (ecFollowTupleFOM k (addrTupleDim k c d) (ecStepBudget k c d) (some none) none
              (fun i => some (some (0, i))))
            (FOMFormula.inputRel (L := ecLanguage k (Option A)) (ECRel.label (some a))
              fun _ => none))))
    | _, .anc =>
        FOMFormula.exs (addrTupleDim k c d) (FOMFormula.exs (addrTupleDim k c d) (FOMFormula.and
          (isValidTupleAddrWithHighL k (addrTupleDim k c d)
            (fun j => .inl (.inl (0, j))) (fun j => .inl (.inr j)))
          (FOMFormula.and
            (isValidTupleAddrWithHighL k (addrTupleDim k c d)
              (fun j => .inl (.inl (1, j))) Sum.inr)
            (tupleAddrIsPrefixL (addrTupleDim k c d)
              (fun j => .inl (.inl (0, j))) (fun j => .inl (.inr j))
              (fun j => .inl (.inl (1, j))) Sum.inr))))

theorem unfoldInterp_map {k n c d : ℕ} {A : Type*} (G : KOrderedGraph k A n)
    (hG : G.IsAcyclic) (hdepth : G.dagDepth hG ≤ c * Nat.log 2 n + d) (v₀ : Fin n) :
    ∃ hpos : 0 < (unfoldInterp k A c d).card (G.withMarked v₀).toECOrderedStruct,
      (unfoldInterp k A c d).mapOfPos (G.withMarked v₀).toECOrderedStruct hpos =
        (G.unfoldTree hG v₀).toAncOrderedStruct := by
  set D := addrTupleDim k c d
  set M := ecStepBudget k c d
  set G' := G.withMarked v₀
  have hG' : G'.IsAcyclic := hG
  have hdepth' : G'.dagDepth hG' ≤ c * Nat.log 2 n + d := by
    rw [G.withMarked_dagDepth hG v₀]; exact hdepth
  let _ : (ecLanguage k (Option A)).Structure (Fin n) := G'.toECStructure
  have hcode_lt : ∀ ρ : List (Fin k), (G.follow v₀ ρ).isSome → addrCode k ρ < n ^ D := by
    intro ρ hsome
    obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp hsome
    have hlen := (G.length_le_dagDepth_of_follow hG hw).trans hdepth
    by_cases hn1 : n = 1
    · subst hn1
      have hρ0 : ρ = [] := by
        cases ρ with
        | nil => rfl
        | cons i rest =>
            simp only [KOrderedGraph.follow_cons] at hw
            cases hs : G.succ v₀ i with
            | none => simp [hs] at hw
            | some u =>
                have : u = v₀ := Subsingleton.elim u v₀
                rw [this] at hs; exact absurd (Relation.TransGen.single ⟨i, hs⟩) (hG v₀)
      subst hρ0; simp
    · exact addrCode_lt_pow_dim (by have := G.size_pos; omega) hlen
  let enc : Fin (G.unfoldSize hG v₀) → (Fin D → Fin n) := fun u =>
    lexEquiv.symm ⟨addrCode k (G.unfoldPath hG v₀ u),
      hcode_lt _ (G.unfoldPath_spec hG v₀ u).2⟩
  have henc_rank : ∀ u, lexRank (enc u) = addrCode k (G.unfoldPath hG v₀ u) := fun u =>
    congrArg Fin.val (lexEquiv.apply_symm_apply _)
  have hunrank : ∃ h : (unfoldInterp k A c d).card G'.toECOrderedStruct = G.unfoldSize hG v₀,
      ∀ i, (unfoldInterp k A c d).unrank G'.toECOrderedStruct i = enc (Fin.cast h i) := by
    refine FOMInterp.unrank_eq_of_strictMono (M := G'.toECOrderedStruct) enc ?_ ?_ ?_
    · intro u
      change (unfoldInterp k A c d).domain.Realize (enc u)
      simp only [unfoldInterp, FOMFormula.realize_ex, FOMFormula.realize_and, realize_ecLabel,
        realize_ecFollowTupleFOM_of_depth G' hG' hdepth', Option.elim_some, Option.elim_none]
      refine ⟨v₀, G.unfoldEnd hG v₀ u, rfl, G.unfoldPath hG v₀ u, (henc_rank u).symm, ?_⟩
      rw [G.withMarked_follow]; exact G.follow_unfoldPath hG v₀ u
    · intro x hx
      let x' : Fin D → Fin n := x
      have hx' : (unfoldInterp k A c d).domain.Realize x' := hx
      simp only [unfoldInterp, FOMFormula.realize_ex, FOMFormula.realize_and, realize_ecLabel,
        realize_ecFollowTupleFOM_of_depth G' hG' hdepth', Option.elim_some, Option.elim_none] at hx'
      obtain ⟨v0', w, hv0, ρ, hcode, hfol⟩ := hx'
      change v0' = v₀ at hv0; subst v0'
      rw [G.withMarked_follow] at hfol
      obtain ⟨u, hu⟩ := G.exists_unfoldPath_eq hG v₀ (Option.isSome_iff_exists.mpr ⟨w, hfol⟩)
      refine ⟨u, lexEquiv.injective (Fin.ext ?_)⟩
      change lexRank (enc u) = lexRank x'
      rw [henc_rank u, hu, hcode]
    · intro u v huv
      change lexRank (enc u) < lexRank (enc v)
      rw [henc_rank u, henc_rank v]
      exact G.unfoldPath_code_strictMono hG v₀ huv
  obtain ⟨hc, hu⟩ := hunrank
  refine ⟨hc.symm ▸ G.unfoldCodes_card_pos hG v₀, OrderedStruct.ext hc fun {r} R x => ?_⟩
  have hux : ∀ j : Fin r,
      lexRank (fun i => (unfoldInterp k A c d).unrank G'.toECOrderedStruct (x j) i) =
        addrCode k (G.unfoldPath hG v₀ (Fin.cast hc (x j))) := fun j => by
    have h1 : (unfoldInterp k A c d).unrank G'.toECOrderedStruct (x j) =
        enc (Fin.cast hc (x j)) := hu (x j)
    exact (congrArg lexRank h1).trans (henc_rank _)
  have hh_lt : ∀ j : Fin r,
      (G.unfoldPath hG v₀ (Fin.cast hc (x j))).length * bitWidth k < n ^ D := fun j => by
    by_cases hρ : G.unfoldPath hG v₀ (Fin.cast hc (x j)) = []
    · rw [hρ, List.length_nil, zero_mul]; exact Nat.pow_pos G.size_pos
    · exact lt_trans Nat.lt_two_pow_self
        (lt_of_le_of_lt (addrCode_bounds hρ).1 (hcode_lt _ (G.unfoldPath_spec hG v₀ _).2))
  let env : Fin r × Fin D → Fin n :=
    fun p => (unfoldInterp k A c d).unrank G'.toECOrderedStruct (x p.1) p.2
  cases R with
  | edge i =>
      have hrel_eq : (unfoldInterp k A c d).rel (TreeAncRel.edge i) =
          FOMFormula.exs D (FOMFormula.exs D (FOMFormula.and
            (isValidTupleAddrWithHighL k D (fun j => .inl (.inl (0, j))) (fun j => .inl (.inr j)))
            (FOMFormula.and
              (isValidTupleAddrWithHighL k D (fun j => .inl (.inl (1, j))) Sum.inr)
              (tupleAddrIsChildL k D i
                (fun j => .inl (.inl (0, j))) (fun j => .inl (.inr j))
                (fun j => .inl (.inl (1, j))) Sum.inr)))) := rfl
      change ((unfoldInterp k A c d).rel (TreeAncRel.edge i)).Realize env ↔
        (G.unfoldTree hG v₀).succ (Fin.cast hc (x 0)) i = some (Fin.cast hc (x 1))
      rw [hrel_eq, G.unfoldTree_succ_iff hG v₀]
      simp only [FOMFormula.realize_exs, FOMFormula.realize_and,
        realize_isValidTupleAddrWithHighL G.size_pos, Sum.elim_inl, Sum.elim_inr]
      constructor
      · rintro ⟨hx0, hy0, ⟨ρ₁, h1, hh1⟩, ⟨ρ₂, h2, hh2⟩, hch⟩
        have h1' : ρ₁ = G.unfoldPath hG v₀ (Fin.cast hc (x 0)) :=
          addrCode_injective k (h1.trans (hux 0))
        have h2' : ρ₂ = G.unfoldPath hG v₀ (Fin.cast hc (x 1)) :=
          addrCode_injective k (h2.trans (hux 1))
        subst h1'; subst h2'
        exact (realize_tupleAddrIsChildL G.size_pos k D i
          (fun j => Sum.inl (Sum.inl (0, j))) (fun j => Sum.inl (Sum.inr j))
          (fun j => Sum.inl (Sum.inl (1, j))) Sum.inr
          (Sum.elim (Sum.elim env hx0) hy0) h1 hh1 h2 hh2).mp hch
      · intro heq
        let hx0 : Fin D → Fin n :=
          lexEquiv.symm ⟨(G.unfoldPath hG v₀ (Fin.cast hc (x 0))).length * bitWidth k, hh_lt 0⟩
        let hy0 : Fin D → Fin n :=
          lexEquiv.symm ⟨(G.unfoldPath hG v₀ (Fin.cast hc (x 1))).length * bitWidth k, hh_lt 1⟩
        have hhx0 : lexRank hx0 = (G.unfoldPath hG v₀ (Fin.cast hc (x 0))).length * bitWidth k :=
          congrArg Fin.val (lexEquiv.apply_symm_apply _)
        have hhy0 : lexRank hy0 = (G.unfoldPath hG v₀ (Fin.cast hc (x 1))).length * bitWidth k :=
          congrArg Fin.val (lexEquiv.apply_symm_apply _)
        refine ⟨hx0, hy0, ⟨_, (hux 0).symm, hhx0⟩, ⟨_, (hux 1).symm, hhy0⟩, ?_⟩
        exact (realize_tupleAddrIsChildL G.size_pos k D i
          (fun j => Sum.inl (Sum.inl (0, j))) (fun j => Sum.inl (Sum.inr j))
          (fun j => Sum.inl (Sum.inl (1, j))) Sum.inr
          (Sum.elim (Sum.elim env hx0) hy0) (hux 0).symm hhx0
          (hux 1).symm hhy0).mpr heq
  | label a =>
      have hrel_eq : (unfoldInterp k A c d).rel (TreeAncRel.label a) =
          FOMFormula.ex (FOMFormula.ex (FOMFormula.and
            (FOMFormula.inputRel (L :=
              ecLanguage k (Option A)) (ECRel.label none) fun _ => some none)
            (FOMFormula.and
              (ecFollowTupleFOM k (addrTupleDim k c d) (ecStepBudget k c d) (some none) none
                (fun i => some (some (0, i))))
              (FOMFormula.inputRel (L := ecLanguage k (Option A)) (ECRel.label (some a))
                fun _ => none)))) := rfl
      change ((unfoldInterp k A c d).rel (TreeAncRel.label a)).Realize env ↔
        (G.unfoldTree hG v₀).label (Fin.cast hc (x 0)) a
      rw [hrel_eq, G.unfoldTree_label_iff hG v₀]
      simp only [FOMFormula.realize_ex, FOMFormula.realize_and, realize_ecLabel,
        realize_ecFollowTupleFOM_of_depth G' hG' hdepth', Option.elim_some, Option.elim_none]
      constructor
      · rintro ⟨v0', w, hv0, ⟨ρ, hcode, hfol⟩, hla⟩
        change v0' = v₀ at hv0; subst v0'
        rw [G.withMarked_follow] at hfol
        have hρ_eq : ρ = G.unfoldPath hG v₀ (Fin.cast hc (x 0)) :=
          addrCode_injective k (hcode.trans (hux 0))
        subst hρ_eq
        have hw_eq : w = G.unfoldEnd hG v₀ (Fin.cast hc (x 0)) :=
          Option.some.inj (hfol.symm.trans (G.follow_unfoldPath hG v₀ _))
        exact hw_eq ▸ hla
      · intro hla
        refine ⟨v₀, G.unfoldEnd hG v₀ (Fin.cast hc (x 0)), rfl,
          ⟨_, (hux 0).symm, ?_⟩, hla⟩
        rw [G.withMarked_follow]; exact G.follow_unfoldPath hG v₀ _
  | anc =>
      have hrel_eq : (unfoldInterp k A c d).rel TreeAncRel.anc =
          FOMFormula.exs D (FOMFormula.exs D (FOMFormula.and
            (isValidTupleAddrWithHighL k D (fun j => .inl (.inl (0, j))) (fun j => .inl (.inr j)))
            (FOMFormula.and
              (isValidTupleAddrWithHighL k D (fun j => .inl (.inl (1, j))) Sum.inr)
              (tupleAddrIsPrefixL D
                (fun j => .inl (.inl (0, j))) (fun j => .inl (.inr j))
                (fun j => .inl (.inl (1, j))) Sum.inr)))) := rfl
      change ((unfoldInterp k A c d).rel TreeAncRel.anc).Realize env ↔
        (G.unfoldTree hG v₀).Anc (Fin.cast hc (x 0)) (Fin.cast hc (x 1))
      rw [hrel_eq, G.unfoldTree_anc_iff hG v₀]
      simp only [FOMFormula.realize_exs, FOMFormula.realize_and,
        realize_isValidTupleAddrWithHighL G.size_pos, Sum.elim_inl, Sum.elim_inr]
      constructor
      · rintro ⟨hx0, hy0, ⟨ρ₁, h1, hh1⟩, ⟨ρ₂, h2, hh2⟩, hpref⟩
        have h1' : ρ₁ = G.unfoldPath hG v₀ (Fin.cast hc (x 0)) :=
          addrCode_injective k (h1.trans (hux 0))
        have h2' : ρ₂ = G.unfoldPath hG v₀ (Fin.cast hc (x 1)) :=
          addrCode_injective k (h2.trans (hux 1))
        subst h1'; subst h2'
        exact (realize_tupleAddrIsPrefixL G.size_pos k D
          (fun j => Sum.inl (Sum.inl (0, j))) (fun j => Sum.inl (Sum.inr j))
          (fun j => Sum.inl (Sum.inl (1, j))) Sum.inr
          (Sum.elim (Sum.elim env hx0) hy0) h1 hh1 h2 hh2).mp hpref
      · intro hpref
        let hx0 : Fin D → Fin n :=
          lexEquiv.symm ⟨(G.unfoldPath hG v₀ (Fin.cast hc (x 0))).length * bitWidth k, hh_lt 0⟩
        let hy0 : Fin D → Fin n :=
          lexEquiv.symm ⟨(G.unfoldPath hG v₀ (Fin.cast hc (x 1))).length * bitWidth k, hh_lt 1⟩
        have hhx0 : lexRank hx0 = (G.unfoldPath hG v₀ (Fin.cast hc (x 0))).length * bitWidth k :=
          congrArg Fin.val (lexEquiv.apply_symm_apply _)
        have hhy0 : lexRank hy0 = (G.unfoldPath hG v₀ (Fin.cast hc (x 1))).length * bitWidth k :=
          congrArg Fin.val (lexEquiv.apply_symm_apply _)
        refine ⟨hx0, hy0, ⟨_, (hux 0).symm, hhx0⟩, ⟨_, (hux 1).symm, hhy0⟩, ?_⟩
        exact (realize_tupleAddrIsPrefixL G.size_pos k D
          (fun j => Sum.inl (Sum.inl (0, j))) (fun j => Sum.inl (Sum.inr j))
          (fun j => Sum.inl (Sum.inl (1, j))) Sum.inr
          (Sum.elim (Sum.elim env hx0) hy0) (hux 0).symm hhx0
          (hux 1).symm hhy0).mpr hpref

/-- **Lemma 3.3 (`lem:unfold`)**: For any constants `c, d : ℕ`, unfolding a `k`-ordered dag `G`
of size `n` and depth `≤ c · log₂ n + d` from a marked node `v₀` (given in EC-representation) to
the ancestor representation of `unfold(G, v₀)` is FOM-computable. -/
theorem unfold_fomComputable (k : ℕ) (A : Type*) (c d : ℕ) :
    FOMComputableOn
      (fun M : OrderedStruct (ecLanguage k (Option A)) =>
        ∃ (G : KOrderedGraph k A M.size) (hG : G.IsAcyclic) (v₀ : Fin M.size),
          G.dagDepth hG ≤ c * Nat.log 2 M.size + d ∧
          M = (G.withMarked v₀).toECOrderedStruct)
      (fun _M hM =>
        let G := Classical.choose hM
        let hG := Classical.choose (Classical.choose_spec hM)
        let v₀ := Classical.choose (Classical.choose_spec (Classical.choose_spec hM))
        (G.unfoldTree hG v₀).toAncOrderedStruct) := by
  refine FOMComputableOn.of_interp (unfoldInterp k A c d)
    (fun M hM => by
      obtain ⟨hdepth, hMeq⟩ :=
        Classical.choose_spec (Classical.choose_spec (Classical.choose_spec hM))
      rw [hMeq]
      exact (unfoldInterp_map _ _ hdepth _).1)
    (fun M hM => by
      obtain ⟨hdepth, hMeq⟩ :=
        Classical.choose_spec (Classical.choose_spec (Classical.choose_spec hM))
      obtain ⟨hpos, hm⟩ := unfoldInterp_map _ _ hdepth _
      have hcast : ∀ {M₁ M₂ : OrderedStruct (ecLanguage k (Option A))} (h : M₁ = M₂)
          (h1 : 0 < (unfoldInterp k A c d).card M₁) (h2 : 0 < (unfoldInterp k A c d).card M₂),
          (unfoldInterp k A c d).mapOfPos M₁ h1 = (unfoldInterp k A c d).mapOfPos M₂ h2 := by
        rintro _ _ rfl _ _; rfl
      exact (hcast hMeq _ hpos).trans hm)

end DagUnfold

/-! ### Lemma 3.4 (`lem:circuit-unfold`): Unfolding a log-depth circuit to an equivalent term -/

section CircuitUnfold

namespace SortedCircuit

variable {S : Type*} [Fintype S] [DecidableEq S] {σ : SortedSignature S}

/-- EC-representation of a circuit `C` with its distinguished output gate `C.out` marked. -/
@[expose] def toECOrderedStruct (C : SortedCircuit σ) :
    OrderedStruct (ecLanguage (max 1 σ.maxRank) (Option (CircuitLabel σ))) :=
  (C.graph.withMarked C.out).toECOrderedStruct

theorem toECOrderedStruct_eq (C : SortedCircuit σ) :
    C.toECOrderedStruct = (C.graph.withMarked C.out).toECOrderedStruct := by rfl

private theorem op_of_copyFree (C : SortedCircuit σ) (hcf : C.CopyFree) (v : Fin C.size) :
    ∃ f : σ.Op, C.gateLabel v = .op f := by
  cases hl : C.gateLabel v with
  | op f => exact ⟨f, rfl⟩
  | copy => exact absurd hl (hcf v)

private theorem op_sort_of_copyFree (C : SortedCircuit σ) {v : Fin C.size} {f : σ.Op}
    (hl : C.gateLabel v = .op f) : C.gateSort v = σ.outSort f := by
  have h := C.wellTyped v; rw [hl] at h; exact h.1

private theorem op_child_of_copyFree (C : SortedCircuit σ) {v : Fin C.size} {f : σ.Op}
    (hl : C.gateLabel v = .op f) (i : Fin (σ.arity f)) :
    ∃ w, C.graph.succ v ⟨i.val, lt_of_lt_of_le i.isLt
        ((σ.arity_le_maxRank f).trans (Nat.le_max_right _ _))⟩ = some w ∧
      C.gateSort w = σ.argSort f i := by
  have h := C.wellTyped v; rw [hl] at h
  have hi := h.2 ⟨i.val, lt_of_lt_of_le i.isLt
    ((σ.arity_le_maxRank f).trans (Nat.le_max_right _ _))⟩
  rwa [dite_eq_left i.isLt] at hi

private theorem op_child_none_of_ge (C : SortedCircuit σ) {v : Fin C.size} {f : σ.Op}
    (hl : C.gateLabel v = .op f) {i : Fin (max 1 σ.maxRank)} (hi : ¬ i.val < σ.arity f) :
    C.graph.succ v i = none := by
  have h := C.wellTyped v; rw [hl] at h
  have h2 := h.2 i; rwa [dite_eq_right hi] at h2

private noncomputable def toSortedTermStep (C : SortedCircuit σ) (hcf : C.CopyFree)
    (v : Fin C.size) (frec : ∀ w, C.graph.Edge v w → SortedTerm σ (C.gateSort w)) :
    SortedTerm σ (C.gateSort v) :=
  let f := Classical.choose (C.op_of_copyFree hcf v)
  have hf : C.gateLabel v = .op f := Classical.choose_spec (C.op_of_copyFree hcf v)
  (C.op_sort_of_copyFree hf).symm ▸ SortedTerm.app f fun i =>
    (Classical.choose_spec (C.op_child_of_copyFree hf i)).2 ▸
      frec (Classical.choose (C.op_child_of_copyFree hf i))
        ⟨_, (Classical.choose_spec (C.op_child_of_copyFree hf i)).1⟩

/-- Unfold a copy-free circuit starting at gate `v` into an equivalent `SortedTerm`. -/
noncomputable def toSortedTermGate (C : SortedCircuit σ) (hcf : C.CopyFree) :
    (v : Fin C.size) → SortedTerm σ (C.gateSort v) :=
  (C.graph.isAcyclic_iff_wf.mp C.acyclic).fix (C.toSortedTermStep hcf)

/-- Equivalent `SortedTerm` obtained by unfolding a copy-free circuit `C` from `C.out`. -/
noncomputable def toSortedTerm (C : SortedCircuit σ) (hcf : C.CopyFree) :
    SortedTerm σ (C.gateSort C.out) :=
  C.toSortedTermGate hcf C.out

private theorem toSortedTermGate_eq (C : SortedCircuit σ) (hcf : C.CopyFree) (v : Fin C.size)
    (f : σ.Op) (hf : C.gateLabel v = .op f) (hs : C.gateSort v = σ.outSort f)
    (w : Fin (σ.arity f) → Fin C.size)
    (hw : ∀ i, C.graph.succ v ⟨i.val, lt_of_lt_of_le i.isLt
      ((σ.arity_le_maxRank f).trans (Nat.le_max_right _ _))⟩ = some (w i))
    (hws : ∀ i, C.gateSort (w i) = σ.argSort f i) :
    C.toSortedTermGate hcf v =
      hs.symm ▸ SortedTerm.app f fun i => hws i ▸ C.toSortedTermGate hcf (w i) := by
  have hcast : ∀ {s : S} {a b : Fin C.size} (hab : a = b)
      (ha : C.gateSort a = s) (hb : C.gateSort b = s),
      ha ▸ C.toSortedTermGate hcf a = hb ▸ C.toSortedTermGate hcf b := by
    rintro _ _ _ rfl _ _; rfl
  unfold toSortedTermGate
  rw [WellFounded.fix_eq]
  dsimp only [toSortedTermStep]
  set f' := Classical.choose (C.op_of_copyFree hcf v)
  have hf' : C.gateLabel v = .op f' := Classical.choose_spec (C.op_of_copyFree hcf v)
  have hfeq : f' = f := by have := hf'.symm.trans hf; injection this
  subst hfeq
  congr 1; congr 1; funext i
  have hweq : Classical.choose (C.op_child_of_copyFree hf' i) = w i :=
    Option.some.inj ((Classical.choose_spec (C.op_child_of_copyFree hf' i)).1.symm.trans (hw i))
  exact hcast hweq _ _

/-- Evaluating the unfolded term `C.toSortedTerm hcf` in any `σ`-algebra `𝒜` gives the exact same
value as evaluating the circuit `C`. -/
theorem eval_toSortedTermGate (C : SortedCircuit σ) (𝒜 : SortedAlgebra σ) (hcf : C.CopyFree)
    (v : Fin C.size) :
    (C.toSortedTermGate hcf v).eval 𝒜 = C.evalGate 𝒜 v := by
  induction v using (C.graph.isAcyclic_iff_wf.mp C.acyclic).induction with
  | h v ih =>
      obtain ⟨f, hf⟩ := C.op_of_copyFree hcf v
      have hs := C.op_sort_of_copyFree hf
      let w : Fin (σ.arity f) → Fin C.size :=
        fun i => Classical.choose (C.op_child_of_copyFree hf i)
      have hw : ∀ i, C.graph.succ v ⟨i.val, lt_of_lt_of_le i.isLt
          ((σ.arity_le_maxRank f).trans (Nat.le_max_right _ _))⟩ = some (w i) :=
        fun i => (Classical.choose_spec (C.op_child_of_copyFree hf i)).1
      have hws : ∀ i, C.gateSort (w i) = σ.argSort f i :=
        fun i => (Classical.choose_spec (C.op_child_of_copyFree hf i)).2
      rw [C.toSortedTermGate_eq hcf v f hf hs w hw hws,
        C.evalGate_op 𝒜 v f hf hs w hw hws]
      have hcast_eval : ∀ {s₁ s₂ : S} (h : s₁ = s₂) (t : SortedTerm σ s₁),
          (h ▸ t).eval 𝒜 = SortedCircuit.castSort 𝒜 h (t.eval 𝒜) := by
        rintro _ _ rfl _; rfl
      rw [hcast_eval, SortedTerm.eval_app]
      congr 1; congr 1; funext i
      rw [hcast_eval, ih (w i) ⟨_, hw i⟩]

theorem eval_toSortedTerm (C : SortedCircuit σ) (𝒜 : SortedAlgebra σ) (hcf : C.CopyFree) :
    (C.toSortedTerm hcf).eval 𝒜 = C.eval 𝒜 := by
  unfold toSortedTerm
  rw [C.eval_eq_evalGate 𝒜]
  exact C.eval_toSortedTermGate 𝒜 hcf C.out

theorem toSortedTerm_eq_gate (C : SortedCircuit σ) (hcf : C.CopyFree) :
    C.toSortedTerm hcf = C.toSortedTermGate hcf C.out := by rfl

/-- Project a `(max 1 σ.maxRank)`-ordered `CircuitLabel σ`-tree down to a `σ.maxRank`-ordered
`σ.Op`-tree by keeping edges `< σ.maxRank` and operator labels `.op f`. -/
def projCircuitTree {n : ℕ} (T : KOrderedTree (max 1 σ.maxRank) (CircuitLabel σ) n)
    (hno_extra : ∀ u (i : Fin (max 1 σ.maxRank)), ¬ i.val < σ.maxRank → T.succ u i = none) :
    KOrderedTree σ.maxRank σ.Op n where
  size_pos := T.size_pos
  succ u i := T.succ u ⟨i.val, lt_of_lt_of_le i.isLt (Nat.le_max_right 1 _)⟩
  label u f := T.label u (.op f)
  root := T.root
  acyclic := by
    have hsub : ∀ a b,
        Relation.TransGen (fun x y => ∃ i : Fin σ.maxRank,
          T.succ x ⟨i.val, lt_of_lt_of_le i.isLt (Nat.le_max_right 1 _)⟩ = some y) a b →
        Relation.TransGen T.Edge a b := by
      intro a b h
      induction h with
      | single h => obtain ⟨i, hi⟩ := h; exact Relation.TransGen.single ⟨_, hi⟩
      | tail _ h ih => obtain ⟨i, hi⟩ := h; exact Relation.TransGen.tail ih ⟨_, hi⟩
    intro u htr
    exact T.acyclic u (hsub u u htr)
  edge_disjoint := fun u i j v hi hj =>
    Fin.ext (congrArg (Fin.val : Fin (max 1 σ.maxRank) → ℕ) (T.edge_disjoint u _ _ v hi hj))
  root_no_parent := fun u i => T.root_no_parent u _
  unique_parent := fun v hv => by
    obtain ⟨u, ⟨i, hi⟩, huniq⟩ := T.unique_parent v hv
    have hilt : i.val < σ.maxRank := by
      by_contra hge; exact Option.some_ne_none v (hi.symm.trans (hno_extra u i hge))
    refine ⟨u, ⟨⟨i.val, hilt⟩, hi⟩, fun u' ⟨j, hj⟩ => huniq u' ⟨_, hj⟩⟩

theorem projCircuitTree_succ {n : ℕ} (T : KOrderedTree (max 1 σ.maxRank) (CircuitLabel σ) n)
    (hno : ∀ u (i : Fin (max 1 σ.maxRank)), ¬ i.val < σ.maxRank → T.succ u i = none)
    (u : Fin n) (i : Fin σ.maxRank) :
    (projCircuitTree T hno).succ u i =
      T.succ u ⟨i.val, lt_of_lt_of_le i.isLt (Nat.le_max_right 1 _)⟩ := by rfl

theorem projCircuitTree_label {n : ℕ} (T : KOrderedTree (max 1 σ.maxRank) (CircuitLabel σ) n)
    (hno : ∀ u (i : Fin (max 1 σ.maxRank)), ¬ i.val < σ.maxRank → T.succ u i = none)
    (u : Fin n) (f : σ.Op) :
    (projCircuitTree T hno).label u f ↔ T.label u (.op f) := by rfl

theorem unfoldTree_no_extra (C : SortedCircuit σ) (hcf : C.CopyFree) (v : Fin C.size) :
    ∀ (u : Fin (C.graph.unfoldSize C.acyclic v)) (i : Fin (max 1 σ.maxRank)),
      ¬ i.val < σ.maxRank → (C.graph.unfoldTree C.acyclic v).succ u i = none := by
  intro u i hi
  by_contra hne
  obtain ⟨w, hw⟩ := Option.ne_none_iff_exists'.mp hne
  have hpath := (C.graph.unfoldTree_succ_iff C.acyclic v u w i).mp hw
  have hfol := (C.graph.unfoldPath_spec C.acyclic v w).2
  rw [hpath, KOrderedGraph.follow_append, C.graph.follow_unfoldPath] at hfol
  obtain ⟨f, hf⟩ := C.op_of_copyFree hcf (C.graph.unfoldEnd C.acyclic v u)
  have hge : ¬ i.val < σ.arity f := fun hlt => hi (lt_of_lt_of_le hlt (σ.arity_le_maxRank f))
  simp [KOrderedGraph.follow_cons, C.op_child_none_of_ge hf hge] at hfol

/-- Canonical isomorphism between the projected unfolding tree of a copy-free circuit `C` from gate
`v` and `(C.toSortedTermGate hcf v).toTree`. -/
theorem unfoldTree_iso_toTree (C : SortedCircuit σ) (hcf : C.CopyFree) (v : Fin C.size) :
    Nonempty ((projCircuitTree (C.graph.unfoldTree C.acyclic v) (C.unfoldTree_no_extra hcf v)).Iso
      (C.toSortedTermGate hcf v).toTree) := by
  induction v using (C.graph.isAcyclic_iff_wf.mp C.acyclic).induction with
  | h v ih =>
      classical
      obtain ⟨f, hf⟩ := C.op_of_copyFree hcf v
      have hs := C.op_sort_of_copyFree hf
      let w : Fin (σ.arity f) → Fin C.size :=
        fun i => Classical.choose (C.op_child_of_copyFree hf i)
      have hw : ∀ i, C.graph.succ v ⟨i.val, lt_of_lt_of_le i.isLt
          ((σ.arity_le_maxRank f).trans (Nat.le_max_right _ _))⟩ = some (w i) :=
        fun i => (Classical.choose_spec (C.op_child_of_copyFree hf i)).1
      have hws : ∀ i, C.gateSort (w i) = σ.argSort f i :=
        fun i => (Classical.choose_spec (C.op_child_of_copyFree hf i)).2
      let eSub : ∀ i : Fin (σ.arity f), _ := fun i => Classical.choice (ih (w i) ⟨_, hw i⟩)
      -- Cast term equality to `SortedTerm.app f args`
      have hterm := C.toSortedTermGate_eq hcf v f hf hs w hw hws
      have hcast_iso : ∀ {s₁ s₂ : S} (h : s₁ = s₂) (t : SortedTerm σ s₁),
          Nonempty (t.toTree.Iso (h ▸ t).toTree) := by
        rintro _ _ rfl _; exact ⟨⟨Equiv.refl _, fun _ _ _ => Iff.rfl, fun _ _ => Iff.rfl⟩⟩
      let args : ∀ i : Fin (σ.arity f), SortedTerm σ (σ.argSort f i) :=
        fun i => hws i ▸ C.toSortedTermGate hcf (w i)
      let eArg : ∀ i : Fin (σ.arity f),
          (projCircuitTree (C.graph.unfoldTree C.acyclic (w i)) _).Iso (args i).toTree :=
        fun i =>
          let e1 := eSub i
          let e2 := Classical.choice (hcast_iso (hws i) (C.toSortedTermGate hcf (w i)))
          ⟨e1.toEquiv.trans e2.toEquiv,
            fun u d z => (e1.map_succ u d z).trans (e2.map_succ _ d _),
            fun u a => (e1.map_label u a).trans (e2.map_label _ a)⟩
      -- Map every path in `unfold(C.graph, v)` to the corresponding node in `(SortedTerm.app f
      -- args).toTree`
      let tApp : SortedTerm σ (σ.outSort f) := SortedTerm.app f args
      have hcons_iff : ∀ (d : Fin (max 1 σ.maxRank)) (rest : List (Fin (max 1 σ.maxRank))),
          (C.graph.follow v (d :: rest)).isSome ↔
            ∃ hlt : d.val < σ.arity f, (C.graph.follow (w ⟨d.val, hlt⟩) rest).isSome := by
        intro d rest
        simp only [KOrderedGraph.follow_cons]
        by_cases hlt : d.val < σ.arity f
        · rw [hw ⟨d.val, hlt⟩]; exact ⟨fun h => ⟨hlt, h⟩, fun ⟨_, h⟩ => h⟩
        · rw [C.op_child_none_of_ge hf hlt]; simp [hlt]
      -- Build the bijection `Fin (unfoldSize v) ≃ Fin tApp.size`
      let toNode : Fin (C.graph.unfoldSize C.acyclic v) → Fin tApp.size := fun u =>
        match h : C.graph.unfoldPath C.acyclic v u with
        | [] => ⟨0, tApp.size_pos⟩
        | d :: rest =>
            have hsome : (C.graph.follow v (d :: rest)).isSome :=
              h ▸ (C.graph.unfoldPath_spec C.acyclic v u).2
            have hlt : d.val < σ.arity f := ((hcons_iff d rest).mp hsome).1
            have hrest : (C.graph.follow (w ⟨d.val, hlt⟩) rest).isSome :=
              ((hcons_iff d rest).mp hsome).2
            let idx : Fin (σ.arity f) := ⟨d.val, hlt⟩
            let u' := Classical.choose (C.graph.exists_unfoldPath_eq C.acyclic (w idx) hrest)
            let sub := (eArg idx).toEquiv u'
            ⟨1 + blockStart (fun j => (args j).size) idx + sub.val, by
              have := blockStart_add_lt_sum (fun j => (args j).size) idx sub.isLt
              simp only [tApp, SortedTerm.size_app]; omega⟩
      have htoNode_nil : ∀ u, C.graph.unfoldPath C.acyclic v u = [] →
          toNode u = ⟨0, tApp.size_pos⟩ := fun u hu => by
        simp only [toNode]; split
        · rfl
        · rename_i h'; rw [hu] at h'; cases h'
      have htoNode_cons : ∀ u d rest (h : C.graph.unfoldPath C.acyclic v u = d :: rest)
          (hlt : d.val < σ.arity f) (u' : Fin (C.graph.unfoldSize C.acyclic (w ⟨d.val, hlt⟩))),
          C.graph.unfoldPath C.acyclic (w ⟨d.val, hlt⟩) u' = rest →
          toNode u = ⟨1 + blockStart (fun j => (args j).size) ⟨d.val, hlt⟩ +
            ((eArg ⟨d.val, hlt⟩).toEquiv u').val, by
              have := blockStart_add_lt_sum (fun j => (args j).size) ⟨d.val, hlt⟩
                ((eArg ⟨d.val, hlt⟩).toEquiv u').isLt
              simp only [tApp, SortedTerm.size_app]; omega⟩ := by
        intro u d rest h hlt u' hu'
        simp only [toNode]; split
        · rename_i h'; rw [h] at h'; cases h'
        · rename_i d' rest' h'
          rw [h] at h'; injection h' with hd hr; subst hd; subst hr
          have hrest : (C.graph.follow (w ⟨d.val, hlt⟩) rest).isSome :=
            ((hcons_iff d rest).mp (h ▸ (C.graph.unfoldPath_spec C.acyclic v u).2)).2
          have hu_eq : Classical.choose (C.graph.exists_unfoldPath_eq C.acyclic (w ⟨d.val,
            hlt⟩) hrest) =
              u' := C.graph.unfoldPath_injective C.acyclic (w ⟨d.val, hlt⟩)
            ((Classical.choose_spec (C.graph.exists_unfoldPath_eq C.acyclic (w ⟨d.val,
              hlt⟩) hrest)).trans
              hu'.symm)
          simp only [hu_eq]
      have hinj : Function.Injective toNode := by
        intro u₁ u₂ heq
        cases hp1 : C.graph.unfoldPath C.acyclic v u₁ with
        | nil =>
            cases hp2 : C.graph.unfoldPath C.acyclic v u₂ with
            | nil => exact C.graph.unfoldPath_injective C.acyclic v (hp1.trans hp2.symm)
            | cons d₂ rest₂ =>
                have h2 := (hcons_iff d₂ rest₂).mp
                  (hp2 ▸ (C.graph.unfoldPath_spec C.acyclic v u₂).2)
                obtain ⟨u₂', hu₂'⟩ := C.graph.exists_unfoldPath_eq C.acyclic (w ⟨d₂.val, h2.1⟩) h2.2
                rw [htoNode_nil u₁ hp1, htoNode_cons u₂ d₂ rest₂ hp2 h2.1 u₂' hu₂'] at heq
                have hval := congrArg Fin.val heq; dsimp only at hval; omega
        | cons d₁ rest₁ =>
            have h1 := (hcons_iff d₁ rest₁).mp (hp1 ▸ (C.graph.unfoldPath_spec C.acyclic v u₁).2)
            obtain ⟨u₁', hu₁'⟩ := C.graph.exists_unfoldPath_eq C.acyclic (w ⟨d₁.val, h1.1⟩) h1.2
            cases hp2 : C.graph.unfoldPath C.acyclic v u₂ with
            | nil =>
                rw [htoNode_cons u₁ d₁ rest₁ hp1 h1.1 u₁' hu₁', htoNode_nil u₂ hp2] at heq
                have hval := congrArg Fin.val heq; dsimp only at hval; omega
            | cons d₂ rest₂ =>
                have h2 := (hcons_iff d₂ rest₂).mp
                  (hp2 ▸ (C.graph.unfoldPath_spec C.acyclic v u₂).2)
                obtain ⟨u₂', hu₂'⟩ := C.graph.exists_unfoldPath_eq C.acyclic (w ⟨d₂.val, h2.1⟩) h2.2
                rw [htoNode_cons u₁ d₁ rest₁ hp1 h1.1 u₁' hu₁',
                  htoNode_cons u₂ d₂ rest₂ hp2 h2.1 u₂' hu₂'] at heq
                have hval := congrArg Fin.val heq
                dsimp only at hval
                have ⟨hidx, hoff⟩ := blockStart_inj (fun j => (args j).size)
                  ((eArg ⟨d₁.val, h1.1⟩).toEquiv u₁').isLt
                  ((eArg ⟨d₂.val, h2.1⟩).toEquiv u₂').isLt (by omega)
                have hd_eq : d₁ = d₂ := Fin.ext (congrArg (Fin.val : Fin (σ.arity f) → ℕ) hidx)
                subst hd_eq
                have hu'_eq : u₁' = u₂' := (eArg ⟨d₁.val, h1.1⟩).toEquiv.injective (Fin.ext hoff)
                subst hu'_eq
                exact C.graph.unfoldPath_injective C.acyclic v
                  (hp1.trans (by rw [← hu₁', hu₂', ← hp2]))
      have hsurj : Function.Surjective toNode := by
        intro z
        by_cases hz : z.val = 0
        · refine ⟨⟨0, C.graph.unfoldCodes_card_pos C.acyclic v⟩, ?_⟩
          rw [htoNode_nil _ (C.graph.unfoldPath_zero C.acyclic v)]; exact Fin.ext hz.symm
        · have hlt : z.val - 1 < ∑ j : Fin (σ.arity f), (args j).size := by
            have := z.isLt; simp only [tApp, SortedTerm.size_app] at this; omega
          let dec := blockDecomp (fun j => (args j).size) (z.val - 1) hlt
          have hdec := blockStart_blockDecomp (fun j => (args j).size) (z.val - 1) hlt
          let u' := (eArg dec.1).toEquiv.symm dec.2
          let d : Fin (max 1 σ.maxRank) :=
            ⟨dec.1.val,
              lt_of_lt_of_le dec.1.isLt ((σ.arity_le_maxRank f).trans (Nat.le_max_right 1 _))⟩
          have hsome : (C.graph.follow v (d :: C.graph.unfoldPath C.acyclic (w dec.1) u')).isSome :=
            (hcons_iff d _).mpr ⟨dec.1.isLt, (C.graph.unfoldPath_spec C.acyclic (w dec.1) u').2⟩
          obtain ⟨u, hu⟩ := C.graph.exists_unfoldPath_eq C.acyclic v hsome
          refine ⟨u, ?_⟩
          rw [htoNode_cons u d _ hu dec.1.isLt u' rfl]
          apply Fin.ext; dsimp only [u', d]
          change 1 + blockStart (fun j => (args j).size) dec.1 +
            ((eArg dec.1).toEquiv ((eArg dec.1).toEquiv.symm dec.2)).val = z.val
          rw [Equiv.apply_symm_apply]
          change blockStart (fun j => (args j).size) dec.1 + dec.2.val = z.val - 1 at hdec
          omega
      let eqv : Fin (C.graph.unfoldSize C.acyclic v) ≃ Fin tApp.size :=
        Equiv.ofBijective toNode ⟨hinj, hsurj⟩
      -- Helper to link `tApp.nodeOp` / `tApp.nodeSucc` on `toNode`
      have hlabel_eq : ∀ u a,
          (projCircuitTree (C.graph.unfoldTree C.acyclic v)
            (C.unfoldTree_no_extra hcf v)).label u a ↔
            tApp.toTree.label (eqv u) a := by
        intro u a
        rw [SortedTerm.toTree_label]
        change C.graph.label (C.graph.unfoldEnd C.acyclic v u) (.op a) ↔ tApp.nodeOp (toNode u) = a
        rw [C.label_iff]
        cases hp : C.graph.unfoldPath C.acyclic v u with
        | nil =>
            rw [htoNode_nil u hp]
            have hend : C.graph.unfoldEnd C.acyclic v u = v :=
              Option.some.inj ((C.graph.follow_unfoldPath C.acyclic v u).symm.trans (by simp [hp]))
            rw [hend, hf, SortedTerm.nodeOp_root]
            exact ⟨fun h => by injection h, fun h => by rw [h]⟩
        | cons d rest =>
            have h1 := (hcons_iff d rest).mp (hp ▸ (C.graph.unfoldPath_spec C.acyclic v u).2)
            obtain ⟨u', hu'⟩ := C.graph.exists_unfoldPath_eq C.acyclic (w ⟨d.val, h1.1⟩) h1.2
            rw [htoNode_cons u d rest hp h1.1 u' hu']
            have hend : C.graph.unfoldEnd C.acyclic v u =
                C.graph.unfoldEnd C.acyclic (w ⟨d.val, h1.1⟩) u' := by
              have h1f := C.graph.follow_unfoldPath C.acyclic v u
              rw [hp, KOrderedGraph.follow_cons, hw ⟨d.val, h1.1⟩, ← hu'] at h1f
              dsimp only at h1f
              rw [C.graph.follow_unfoldPath] at h1f
              exact Option.some.inj h1f.symm
            rw [hend]
            have hsub := (eArg ⟨d.val, h1.1⟩).map_label u' a
            rw [SortedTerm.toTree_label] at hsub
            change C.graph.label _ (.op a) ↔
              (args ⟨d.val, h1.1⟩).nodeOp ((eArg _).toEquiv u') = a at hsub
            rw [C.label_iff] at hsub
            rw [hsub]
            have hnop : tApp.nodeOp ⟨1 + blockStart (fun j => (args j).size) ⟨d.val, h1.1⟩ +
                ((eArg ⟨d.val, h1.1⟩).toEquiv u').val, _⟩ =
                (args ⟨d.val, h1.1⟩).nodeOp ((eArg ⟨d.val, h1.1⟩).toEquiv u') :=
              SortedTerm.nodeOp_childNode args ⟨d.val, h1.1⟩ ((eArg ⟨d.val, h1.1⟩).toEquiv u')
            rw [hnop]
      have hsucc_eq : ∀ u (d : Fin σ.maxRank) z,
          (projCircuitTree (C.graph.unfoldTree C.acyclic v)
            (C.unfoldTree_no_extra hcf v)).succ u d = some z ↔
            tApp.toTree.succ (eqv u) d = some (eqv z) := by
        intro u d z
        rw [SortedTerm.toTree_succ]
        change (C.graph.unfoldTree C.acyclic v).succ u
            ⟨d.val, lt_of_lt_of_le d.isLt (Nat.le_max_right 1 _)⟩ = some z ↔
          tApp.nodeSucc (toNode u) d = some (toNode z)
        rw [C.graph.unfoldTree_succ_iff]
        cases hp : C.graph.unfoldPath C.acyclic v u with
        | nil =>
            rw [htoNode_nil u hp, List.nil_append]
            have hns : tApp.nodeSucc ⟨0, tApp.size_pos⟩ d =
                if h : d.val < σ.arity f then
                  some ⟨1 + blockStart (fun j => (args j).size) ⟨d.val, h⟩, by
                    have := blockStart_add_lt_sum (fun j => (args j).size) ⟨d.val, h⟩
                      (args ⟨d.val, h⟩).size_pos
                    simp only [tApp, SortedTerm.size_app]; omega⟩
                else none := by
              dsimp only [tApp]
              rw [SortedTerm.nodeSucc_root]
              split_ifs <;> rfl
            rw [hns]
            by_cases hlt : d.val < σ.arity f
            · simp only [hlt, ↓reduceDIte, Option.some.injEq]
              let d' : Fin (max 1 σ.maxRank) :=
                ⟨d.val, lt_of_lt_of_le d.isLt (Nat.le_max_right 1 _)⟩
              let u0 : Fin (C.graph.unfoldSize C.acyclic (w ⟨d.val, hlt⟩)) :=
                ⟨0, C.graph.unfoldCodes_card_pos C.acyclic (w ⟨d.val, hlt⟩)⟩
              have hu0_path : C.graph.unfoldPath C.acyclic (w ⟨d.val, hlt⟩) u0 = [] :=
                C.graph.unfoldPath_zero C.acyclic _
              have he0 : ((eArg ⟨d.val, hlt⟩).toEquiv u0).val = 0 := by
                have hrt : (eArg ⟨d.val, hlt⟩).toEquiv u0 = ⟨0, (args ⟨d.val, hlt⟩).size_pos⟩ := by
                  by_contra hne
                  have hne' : (eArg ⟨d.val, hlt⟩).toEquiv u0 ≠ (args ⟨d.val, hlt⟩).toTree.root := by
                    rw [SortedTerm.toTree_root]; exact hne
                  obtain ⟨p, ⟨i, hi⟩, _⟩ := (args ⟨d.val, hlt⟩).toTree.unique_parent _ hne'
                  have hp' := ((eArg ⟨d.val, hlt⟩).map_succ ((eArg ⟨d.val,
                    hlt⟩).toEquiv.symm p) i u0).mpr
                    (by simpa using hi)
                  exact (projCircuitTree (C.graph.unfoldTree C.acyclic (w ⟨d.val, hlt⟩))
                    (C.unfoldTree_no_extra hcf _)).root_no_parent _ i hp'
                rw [hrt]
              constructor
              · intro hz
                rw [htoNode_cons z d' [] hz hlt u0 hu0_path]
                apply Fin.ext; dsimp only [d']; omega
              · intro hz
                have hsome : (C.graph.follow v [d']).isSome :=
                  (hcons_iff d' []).mpr ⟨hlt, by simp⟩
                obtain ⟨z', hz'⟩ := C.graph.exists_unfoldPath_eq C.acyclic v hsome
                have htz' : toNode z' = toNode z := by
                  rw [htoNode_cons z' d' [] hz' hlt u0 hu0_path, ← hz]
                  apply Fin.ext; dsimp only [d']; omega
                rw [← hinj htz']; exact hz'
            · simp only [hlt, ↓reduceDIte, reduceCtorEq, iff_false]
              intro hz
              have hsome := (C.graph.unfoldPath_spec C.acyclic v z).2
              rw [hz] at hsome
              exact hlt ((hcons_iff _ []).mp hsome).1
        | cons d₀ rest =>
            have h1 := (hcons_iff d₀ rest).mp (hp ▸ (C.graph.unfoldPath_spec C.acyclic v u).2)
            obtain ⟨u', hu'⟩ := C.graph.exists_unfoldPath_eq C.acyclic (w ⟨d₀.val, h1.1⟩) h1.2
            rw [htoNode_cons u d₀ rest hp h1.1 u' hu']
            have hns : tApp.nodeSucc ⟨1 + blockStart (fun j => (args j).size) ⟨d₀.val, h1.1⟩ +
                ((eArg ⟨d₀.val, h1.1⟩).toEquiv u').val, _⟩ d =
                ((args ⟨d₀.val, h1.1⟩).nodeSucc ((eArg ⟨d₀.val, h1.1⟩).toEquiv u') d).map fun c =>
                  ⟨1 + blockStart (fun j => (args j).size) ⟨d₀.val, h1.1⟩ + c.val, by
                    have := blockStart_add_lt_sum (fun j => (args j).size) ⟨d₀.val, h1.1⟩ c.isLt
                    simp only [tApp, SortedTerm.size_app]; omega⟩ :=
              SortedTerm.nodeSucc_childNode args ⟨d₀.val, h1.1⟩
                ((eArg ⟨d₀.val, h1.1⟩).toEquiv u') d
            rw [hns, Option.map_eq_some_iff]
            let d' : Fin (max 1 σ.maxRank) :=
              ⟨d.val, lt_of_lt_of_le d.isLt (Nat.le_max_right 1 _)⟩
            constructor
            · intro hz
              have hsome := (C.graph.unfoldPath_spec C.acyclic v z).2
              rw [hz, List.cons_append] at hsome
              have hrest_some := ((hcons_iff d₀ (rest ++ [d'])).mp hsome).2
              obtain ⟨z', hz'⟩ :=
                C.graph.exists_unfoldPath_eq C.acyclic (w ⟨d₀.val, h1.1⟩) hrest_some
              have hsub_succ : (args ⟨d₀.val, h1.1⟩).nodeSucc ((eArg ⟨d₀.val, h1.1⟩).toEquiv u') d =
                  some ((eArg ⟨d₀.val, h1.1⟩).toEquiv z') := by
                have hs1 := (eArg ⟨d₀.val, h1.1⟩).map_succ u' d z'
                rw [SortedTerm.toTree_succ] at hs1
                exact hs1.mp ((C.graph.unfoldTree_succ_iff C.acyclic (w ⟨d₀.val,
                  h1.1⟩) u' z' d').mpr
                  (by rw [hz', hu']))
              refine ⟨(eArg ⟨d₀.val, h1.1⟩).toEquiv z', hsub_succ, ?_⟩
              rw [htoNode_cons z d₀ (rest ++ [d']) (by simpa using hz) h1.1 z' hz']
            · rintro ⟨c, hc, hceq⟩
              let z' := (eArg ⟨d₀.val, h1.1⟩).toEquiv.symm c
              have hsub_succ : (C.graph.unfoldTree C.acyclic (w ⟨d₀.val, h1.1⟩)).succ u' d' =
                some z' := by
                have hs1 := (eArg ⟨d₀.val, h1.1⟩).map_succ u' d z'
                rw [SortedTerm.toTree_succ] at hs1
                exact hs1.mpr (by simpa [z'] using hc)
              have hz'_path : C.graph.unfoldPath C.acyclic (w ⟨d₀.val, h1.1⟩) z' =
                rest ++ [d'] := by
                rw [← hu']; exact (C.graph.unfoldTree_succ_iff C.acyclic _ u' z' d').mp hsub_succ
              have hsome : (C.graph.follow v (d₀ :: (rest ++ [d']))).isSome :=
                (hcons_iff d₀ _).mpr ⟨h1.1, hz'_path ▸ (C.graph.unfoldPath_spec C.acyclic _ z').2⟩
              obtain ⟨z0, hz0⟩ := C.graph.exists_unfoldPath_eq C.acyclic v hsome
              have htz0 : toNode z0 = toNode z := by
                rw [htoNode_cons z0 d₀ _ hz0 h1.1 z' hz'_path, ← hceq]
                apply Fin.ext; simp [z']
              rw [← hinj htz0, hz0, List.cons_append]
      let eApp : (projCircuitTree (C.graph.unfoldTree C.acyclic v)
          (C.unfoldTree_no_extra hcf v)).Iso tApp.toTree :=
        ⟨eqv, hsucc_eq, hlabel_eq⟩
      let eFinal := Classical.choice (hcast_iso hs.symm tApp)
      rw [hterm]
      exact ⟨⟨eApp.toEquiv.trans eFinal.toEquiv,
        fun u d z => (eApp.map_succ u d z).trans (eFinal.map_succ _ d _),
        fun u a => (eApp.map_label u a).trans (eFinal.map_label _ a)⟩⟩

/-- `1`-dimensional FOM interpretation projecting
`treeAncLanguage (max 1 σ.maxRank) (CircuitLabel σ)`
to `treeAncLanguage σ.maxRank σ.Op` (dropping unused `.copy` labels and dummy edge when `maxRank =
  0`). -/
private noncomputable def projCircuitTreeInterp (σ : SortedSignature S) :
    FOMInterp (treeAncLanguage (max 1 σ.maxRank) (CircuitLabel σ))
      (treeAncLanguage σ.maxRank σ.Op) 1 where
  domain := .top
  rel {r} R := match r, R with
    | _, .edge i =>
        FOMFormula.inputRel (L := treeAncLanguage (max 1 σ.maxRank) (CircuitLabel σ))
          (TreeAncRel.edge ⟨i.val, lt_of_lt_of_le i.isLt (Nat.le_max_right 1 _)⟩)
          (fun j : Fin 2 => if j.val = 0 then (0, 0) else (1, 0))
    | _, .label f =>
        FOMFormula.inputRel (L := treeAncLanguage (max 1 σ.maxRank) (CircuitLabel σ))
          (TreeAncRel.label (.op f)) fun _ => (0, 0)
    | _, .anc =>
        FOMFormula.inputRel (L := treeAncLanguage (max 1 σ.maxRank) (CircuitLabel σ))
          TreeAncRel.anc (fun j : Fin 2 => if j.val = 0 then (0, 0) else (1, 0))

private theorem projCircuitTreeInterp_map {n : ℕ}
    (T : KOrderedTree (max 1 σ.maxRank) (CircuitLabel σ) n)
    (hno : ∀ u (i : Fin (max 1 σ.maxRank)), ¬ i.val < σ.maxRank → T.succ u i = none) :
    ∃ hpos : 0 < (projCircuitTreeInterp σ).card T.toAncOrderedStruct,
      (projCircuitTreeInterp σ).mapOfPos T.toAncOrderedStruct hpos =
        (projCircuitTree T hno).toAncOrderedStruct := by
  let _ : (treeAncLanguage (max 1 σ.maxRank) (CircuitLabel σ)).Structure (Fin n) := T.toAncStructure
  have hunrank : ∃ h : (projCircuitTreeInterp σ).card T.toAncOrderedStruct = n,
      ∀ i, (projCircuitTreeInterp σ).unrank T.toAncOrderedStruct i = fun _ => Fin.cast h i :=
    FOMInterp.unrank_eq_of_strictMono (M := T.toAncOrderedStruct) (fun v _ => v)
      (fun _ => by simp [projCircuitTreeInterp, FOMFormula.realize_top])
      (fun x _ => ⟨x 0, funext fun j => Subsingleton.elim j 0 ▸ rfl⟩)
      (fun u v huv => by
        have hlr : ∀ a : Fin T.toAncOrderedStruct.size, lexRank (fun _ : Fin 1 => a) = a.val :=
          fun a => by simp [lexRank_apply]
        change lexRank (fun _ : Fin 1 => u) < lexRank (fun _ : Fin 1 => v)
        rw [hlr, hlr]; exact Fin.lt_def.mp huv)
  obtain ⟨hc, hu⟩ := hunrank
  refine ⟨hc.symm ▸ T.size_pos, OrderedStruct.ext hc fun {r} R x => ?_⟩
  have hux : ∀ j : Fin r, (projCircuitTreeInterp σ).unrank T.toAncOrderedStruct (x j) 0 =
      Fin.cast hc (x j) := fun j => congrFun (hu (x j)) 0
  have hanc_eq : ∀ u v, (projCircuitTree T hno).Anc u v ↔ T.Anc u v := by
    intro u v
    have h1 : ∀ a b, (projCircuitTree T hno).Edge a b ↔ T.Edge a b := fun a b => by
      constructor
      · rintro ⟨i, hi⟩; exact ⟨_, hi⟩
      · rintro ⟨i, hi⟩
        have hilt : i.val < σ.maxRank := by
          by_contra hge; exact Option.some_ne_none b (hi.symm.trans (hno a i hge))
        exact ⟨⟨i.val, hilt⟩, hi⟩
    constructor
    · intro h
      induction h with
      | refl => exact Relation.ReflTransGen.refl
      | tail _ e ih => exact Relation.ReflTransGen.tail ih ((h1 _ _).mp e)
    · intro h
      induction h with
      | refl => exact Relation.ReflTransGen.refl
      | tail _ e ih => exact Relation.ReflTransGen.tail ih ((h1 _ _).mpr e)
  let env : Fin r × Fin 1 → Fin n :=
    fun p => (projCircuitTreeInterp σ).unrank T.toAncOrderedStruct (x p.1) p.2
  cases R with
  | edge i =>
      let i' : Fin (max 1 σ.maxRank) := ⟨i.val, lt_of_lt_of_le i.isLt (Nat.le_max_right 1 _)⟩
      change (FOMFormula.inputRel (L := treeAncLanguage (max 1 σ.maxRank) (CircuitLabel σ))
        (TreeAncRel.edge i') _).Realize env ↔
        T.succ (Fin.cast hc (x 0)) i' = some (Fin.cast hc (x 1))
      refine (FOMFormula.realize_inputRel
        (L := treeAncLanguage (max 1 σ.maxRank) (CircuitLabel σ))
        (TreeAncRel.edge i') _ env).trans ?_
      change T.succ (env (0, 0)) i' = some (env (1, 0)) ↔
        T.succ (Fin.cast hc (x 0)) i' = some (Fin.cast hc (x 1))
      simp only [env, hux 0, hux 1]
  | label f =>
      change (FOMFormula.inputRel (L := treeAncLanguage (max 1 σ.maxRank) (CircuitLabel σ))
        (TreeAncRel.label (CircuitLabel.op f)) _).Realize env ↔
        T.label (Fin.cast hc (x 0)) (CircuitLabel.op f)
      refine (FOMFormula.realize_inputRel
        (L := treeAncLanguage (max 1 σ.maxRank) (CircuitLabel σ))
        (TreeAncRel.label (CircuitLabel.op f)) _ env).trans ?_
      change T.label (env (0, 0)) (CircuitLabel.op f) ↔
        T.label (Fin.cast hc (x 0)) (CircuitLabel.op f)
      simp only [env, hux 0]
  | anc =>
      change (FOMFormula.inputRel (L := treeAncLanguage (max 1 σ.maxRank) (CircuitLabel σ))
        TreeAncRel.anc _).Realize env ↔
        (projCircuitTree T hno).Anc (Fin.cast hc (x 0)) (Fin.cast hc (x 1))
      refine (FOMFormula.realize_inputRel
        (L := treeAncLanguage (max 1 σ.maxRank) (CircuitLabel σ))
        TreeAncRel.anc _ env).trans ?_
      change T.Anc (env (0, 0)) (env (1, 0)) ↔
        (projCircuitTree T hno).Anc (Fin.cast hc (x 0)) (Fin.cast hc (x 1))
      simp only [env, hux 0, hux 1, hanc_eq]

private theorem iso_of_toAncOrderedStruct_eq {k n₁ n₂ : ℕ} {A : Type*}
    {T₁ : KOrderedTree k A n₁} {T₂ : KOrderedTree k A n₂}
    (h : T₁.toAncOrderedStruct = T₂.toAncOrderedStruct) : Nonempty (T₁.Iso T₂) := by
  have hsz : n₁ = n₂ := congrArg OrderedStruct.size h
  subst hsz
  have hin : T₁.toAncStructure = T₂.toAncStructure :=
    KOrderedTree.toAncStructure_eq_of_toAncOrderedStruct_eq h
  refine ⟨⟨Equiv.refl _, fun u i v => ?_, fun u a => ?_⟩⟩
  · exact iff_of_eq (congrArg (fun S => S.RelMap (TreeAncRel.edge i) ![u, v]) hin)
  · exact iff_of_eq (congrArg (fun S => S.RelMap (TreeAncRel.label a) ![u]) hin)

/-- **Lemma 3.4 (`lem:circuit-unfold`)**: For any constants `c, d : ℕ` and sort `s : S`, unfolding
a copy-free circuit `C` of size `n`, output sort `s`, and depth `≤ c · log₂ n + d` (given in
EC-representation) to the parenthesized string of its equivalent term `C.toSortedTerm` is
FOM-computable (composing Lemma 3.3 and Lemma 3.1). -/
theorem circuit_unfold_fomComputable (σ : SortedSignature S) (s : S) (c d : ℕ) :
    FOMComputableOn
      (fun M : OrderedStruct (ecLanguage (max 1 σ.maxRank) (Option (CircuitLabel σ))) =>
        ∃ (C : SortedCircuit σ) (_hcf : C.CopyFree) (_hs : C.gateSort C.out = s),
          C.depth ≤ c * Nat.log 2 C.size + d ∧ M = C.toECOrderedStruct)
      (fun _M hM =>
        let C := Classical.choose hM
        let hcf := Classical.choose (Classical.choose_spec hM)
        let hs := Classical.choose (Classical.choose_spec (Classical.choose_spec hM))
        (hs ▸ C.toSortedTerm hcf).toWordOrderedStruct) := by
  -- Compose: unfoldInterp (Lemma 3.3) -> projCircuitTreeInterp -> ancToTermWordInterp (Lemma 3.1)
  have h2 : FOMComputableOn
      (fun M : OrderedStruct (treeAncLanguage (max 1 σ.maxRank) (CircuitLabel σ)) =>
        ∃ (C : SortedCircuit σ) (_hcf : C.CopyFree) (_hs : C.gateSort C.out = s),
          M = (C.graph.unfoldTree C.acyclic C.out).toAncOrderedStruct)
      (fun _M hM =>
        let C := Classical.choose hM
        let hcf := Classical.choose (Classical.choose_spec hM)
        let hs := Classical.choose (Classical.choose_spec (Classical.choose_spec hM))
        (hs ▸ C.toSortedTerm hcf).toWordOrderedStruct) := by
    have hproj : FOMComputableOn
        (fun M : OrderedStruct (treeAncLanguage (max 1 σ.maxRank) (CircuitLabel σ)) =>
          ∃ (C : SortedCircuit σ) (_hcf : C.CopyFree) (_hs : C.gateSort C.out = s),
            M = (C.graph.unfoldTree C.acyclic C.out).toAncOrderedStruct)
        (fun _M hM =>
          let C := Classical.choose hM
          let hcf := Classical.choose (Classical.choose_spec hM)
          (projCircuitTree (C.graph.unfoldTree C.acyclic C.out)
            (C.unfoldTree_no_extra hcf C.out)).toAncOrderedStruct) := by
      refine FOMComputableOn.of_interp (projCircuitTreeInterp σ)
        (fun M hM => by
          have heq := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec hM))
          let C := Classical.choose hM
          let hcf := Classical.choose (Classical.choose_spec hM)
          rw [heq]
          exact (projCircuitTreeInterp_map (C.graph.unfoldTree C.acyclic C.out)
            (C.unfoldTree_no_extra hcf C.out)).1)
        (fun M hM => by
          have heq := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec hM))
          let C := Classical.choose hM
          let hcf := Classical.choose (Classical.choose_spec hM)
          obtain ⟨hpos, hm⟩ := projCircuitTreeInterp_map (C.graph.unfoldTree C.acyclic C.out)
            (C.unfoldTree_no_extra hcf C.out)
          have hcast : ∀ {M₁ M₂ :
              OrderedStruct (treeAncLanguage (max 1 σ.maxRank) (CircuitLabel σ))}
              (h : M₁ = M₂) (h1 : 0 < (projCircuitTreeInterp σ).card M₁)
              (h2 : 0 < (projCircuitTreeInterp σ).card M₂),
              (projCircuitTreeInterp σ).mapOfPos M₁ h1 =
                (projCircuitTreeInterp σ).mapOfPos M₂ h2 := by
            rintro _ _ rfl _ _; rfl
          exact (hcast heq _ hpos).trans hm)
    have hcomp := FOMComputableOn.comp hproj (fun M hM => by
      let C := Classical.choose hM
      let hcf := Classical.choose (Classical.choose_spec hM)
      let hs := Classical.choose (Classical.choose_spec (Classical.choose_spec hM))
      have hiso := C.unfoldTree_iso_toTree hcf C.out
      have hcast_iso : ∀ {s₁ s₂ : S} (h : s₁ = s₂) (t : SortedTerm σ s₁),
          Nonempty (t.toTree.Iso (h ▸ t).toTree) := by
        rintro _ _ rfl _; exact ⟨⟨Equiv.refl _, fun _ _ _ => Iff.rfl, fun _ _ => Iff.rfl⟩⟩
      obtain ⟨e1⟩ := hiso
      obtain ⟨e2⟩ := hcast_iso hs (C.toSortedTerm hcf)
      exact ⟨hs ▸ C.toSortedTerm hcf, _, rfl,
        ⟨⟨e1.toEquiv.trans e2.toEquiv,
          fun u i v => (e1.map_succ u i v).trans (e2.map_succ _ i _),
          fun u a => (e1.map_label u a).trans (e2.map_label _ a)⟩⟩⟩)
      (SortedTerm.anc_to_termWord_fomComputable (σ := σ) s)
    -- Show the two `toWordOrderedStruct` outputs agree because both terms have isomorphic trees!
    obtain ⟨k, I, hI, hmap⟩ := hcomp
    refine ⟨k, I, hI, fun M hM => (hmap M hM).trans ?_⟩
    -- Prove that any two `SortedTerm σ s` with isomorphic trees are equal (hence same word struct)
    have hterm_eq_of_iso : ∀ {s' : S} (t₁ t₂ : SortedTerm σ s'),
        Nonempty (t₁.toTree.Iso t₂.toTree) → t₁.toWordOrderedStruct = t₂.toWordOrderedStruct := by
      intro s' t₁ t₂ ⟨e⟩
      have h1 := SortedTerm.ancToTermWordInterp_map σ t₁.toTree t₂ e
      have h2 := SortedTerm.ancToTermWordInterp_map σ t₁.toTree t₁
        ⟨Equiv.refl _, fun _ _ _ => Iff.rfl, fun _ _ => Iff.rfl⟩
      exact h2.2.symm.trans h1.2
    -- Apply `hterm_eq_of_iso` to `Classical.choose _` and `hs ▸ C.toSortedTerm hcf`
    let C := Classical.choose hM
    let hcf := Classical.choose (Classical.choose_spec hM)
    let hs := Classical.choose (Classical.choose_spec (Classical.choose_spec hM))
    have hcast_iso : ∀ {s₁ s₂ : S} (h : s₁ = s₂) (t : SortedTerm σ s₁),
        Nonempty (t.toTree.Iso (h ▸ t).toTree) := by
      rintro _ _ rfl _; exact ⟨⟨Equiv.refl _, fun _ _ _ => Iff.rfl, fun _ _ => Iff.rfl⟩⟩
    obtain ⟨e1⟩ := C.unfoldTree_iso_toTree hcf C.out
    obtain ⟨e2⟩ := hcast_iso hs (C.toSortedTerm hcf)
    have hEx : ∃ (t : SortedTerm σ s)
        (T : KOrderedTree σ.maxRank σ.Op (C.graph.unfoldSize C.acyclic C.out)),
        (projCircuitTree (C.graph.unfoldTree C.acyclic C.out)
          (C.unfoldTree_no_extra hcf C.out)).toAncOrderedStruct = T.toAncOrderedStruct ∧
        Nonempty (T.Iso t.toTree) :=
      ⟨hs ▸ C.toSortedTerm hcf, projCircuitTree (C.graph.unfoldTree C.acyclic C.out)
          (C.unfoldTree_no_extra hcf C.out), rfl,
        ⟨⟨e1.toEquiv.trans e2.toEquiv,
          fun u i v => (e1.map_succ u i v).trans (e2.map_succ _ i _),
          fun u a => (e1.map_label u a).trans (e2.map_label _ a)⟩⟩⟩
    obtain ⟨T', hT'eq, ⟨e'⟩⟩ := Classical.choose_spec hEx
    -- Both `T'` and `projCircuitTree ...` have the exact same `toAncOrderedStruct`!
    obtain ⟨eT⟩ := iso_of_toAncOrderedStruct_eq hT'eq
    have eComb : (Classical.choose hEx).toTree.Iso (hs ▸ C.toSortedTerm hcf).toTree :=
      ⟨e'.toEquiv.symm.trans (eT.toEquiv.symm.trans (e1.toEquiv.trans e2.toEquiv)),
        fun u i v => by
          have h1 := (e'.map_succ (e'.toEquiv.symm u) i (e'.toEquiv.symm v)).symm
          simp only [Equiv.apply_symm_apply] at h1
          have h2 := (eT.map_succ (eT.toEquiv.symm (e'.toEquiv.symm u)) i
            (eT.toEquiv.symm (e'.toEquiv.symm v))).symm
          simp only [Equiv.apply_symm_apply] at h2
          exact h1.trans (h2.trans ((e1.map_succ _ i _).trans (e2.map_succ _ i _))),
        fun u a => by
          have h1 := (e'.map_label (e'.toEquiv.symm u) a).symm
          simp only [Equiv.apply_symm_apply] at h1
          have h2 := (eT.map_label (eT.toEquiv.symm (e'.toEquiv.symm u)) a).symm
          simp only [Equiv.apply_symm_apply] at h2
          exact h1.trans (h2.trans ((e1.map_label _ a).trans (e2.map_label _ a)))⟩
    exact hterm_eq_of_iso _ _ ⟨eComb⟩
  -- Finally compose `unfoldInterp` with `h2` directly!
  obtain ⟨k₂, I₂, hI₂, hmap₂⟩ := h2
  refine FOMComputableOn.of_interp (I₂.comp (unfoldInterp (max 1 σ.maxRank) (CircuitLabel σ) c d))
    (fun M hM => by
      obtain ⟨hdepth, hMeq⟩ :=
        Classical.choose_spec (Classical.choose_spec (Classical.choose_spec hM))
      have hdepth' : (Classical.choose hM).graph.dagDepth (Classical.choose hM).acyclic ≤
          c * Nat.log 2 (Classical.choose hM).size + d := by
        rw [← SortedCircuit.depth_eq_dagDepth]; exact hdepth
      have hpos1 : 0 < (unfoldInterp (max 1 σ.maxRank) (CircuitLabel σ) c d).card M := by
        rw [hMeq]
        exact (unfoldInterp_map (Classical.choose hM).graph (Classical.choose hM).acyclic
          hdepth' (Classical.choose hM).out).1
      exact (I₂.exists_unrank_comp _ M hpos1).1.symm ▸ hI₂ _)
    (fun M hM => by
      obtain ⟨hdepth, hMeq⟩ :=
        Classical.choose_spec (Classical.choose_spec (Classical.choose_spec hM))
      have hdepth' : (Classical.choose hM).graph.dagDepth (Classical.choose hM).acyclic ≤
          c * Nat.log 2 (Classical.choose hM).size + d := by
        rw [← SortedCircuit.depth_eq_dagDepth]; exact hdepth
      let C := Classical.choose hM
      let hcf := Classical.choose (Classical.choose_spec hM)
      let hs := Classical.choose (Classical.choose_spec (Classical.choose_spec hM))
      obtain ⟨hpos1', hm1'⟩ := unfoldInterp_map C.graph C.acyclic hdepth' C.out
      have hpos1 : 0 < (unfoldInterp (max 1 σ.maxRank) (CircuitLabel σ) c d).card M := by
        rwa [hMeq]
      have hm1 : (unfoldInterp (max 1 σ.maxRank) (CircuitLabel σ) c d).mapOfPos M hpos1 =
          (C.graph.unfoldTree C.acyclic C.out).toAncOrderedStruct := by
        have hcast : ∀ {M₁ M₂ :
            OrderedStruct (ecLanguage (max 1 σ.maxRank) (Option (CircuitLabel σ)))}
            (h : M₁ = M₂) (h1 : 0 < (unfoldInterp _ _ c d).card M₁)
            (h2 : 0 < (unfoldInterp _ _ c d).card M₂),
            (unfoldInterp _ _ c d).mapOfPos M₁ h1 = (unfoldInterp _ _ c d).mapOfPos M₂ h2 := by
          rintro _ _ rfl _ _; rfl
        exact (hcast hMeq _ hpos1').trans hm1'
      have hcomp :=
        I₂.map_comp (unfoldInterp (max 1 σ.maxRank) (CircuitLabel σ) c d) M hpos1 (hI₂ _)
      dsimp only at hcomp
      refine hcomp.trans ?_
      have hP2 : ∃ (C' : SortedCircuit σ) (_hcf' : C'.CopyFree) (_hs' : C'.gateSort C'.out = s),
          (unfoldInterp (max 1 σ.maxRank) (CircuitLabel σ) c d).mapOfPos M hpos1 =
            (C'.graph.unfoldTree C'.acyclic C'.out).toAncOrderedStruct :=
        ⟨C, hcf, hs, hm1⟩
      have hm2 := hmap₂ _ hP2
      refine hm2.trans ?_
      -- Both circuits unfold to the same ancestor tree `M'`, hence isomorphic terms, hence same
      -- word struct
      let C' := Classical.choose hP2
      let hcf' := Classical.choose (Classical.choose_spec hP2)
      let hs' := Classical.choose (Classical.choose_spec (Classical.choose_spec hP2))
      have heq_tree : (C.graph.unfoldTree C.acyclic C.out).toAncOrderedStruct =
          (C'.graph.unfoldTree C'.acyclic C'.out).toAncOrderedStruct :=
        hm1.symm.trans (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec hP2)))
      have hterm_eq : (hs' ▸ C'.toSortedTerm hcf').toWordOrderedStruct =
          (hs ▸ C.toSortedTerm hcf).toWordOrderedStruct := by
        obtain ⟨eRaw⟩ := iso_of_toAncOrderedStruct_eq heq_tree
        let eT : (projCircuitTree (C.graph.unfoldTree C.acyclic C.out)
            (C.unfoldTree_no_extra hcf C.out)).Iso
            (projCircuitTree (C'.graph.unfoldTree C'.acyclic C'.out)
              (C'.unfoldTree_no_extra hcf' C'.out)) :=
          ⟨eRaw.toEquiv, fun u i v => eRaw.map_succ u _ v, fun u a => eRaw.map_label u (.op a)⟩
        obtain ⟨e1⟩ := C.unfoldTree_iso_toTree hcf C.out
        obtain ⟨e1'⟩ := C'.unfoldTree_iso_toTree hcf' C'.out
        have hcast_iso : ∀ {s₁ s₂ : S} (h : s₁ = s₂) (t : SortedTerm σ s₁),
            Nonempty (t.toTree.Iso (h ▸ t).toTree) := by
          rintro _ _ rfl _; exact ⟨⟨Equiv.refl _, fun _ _ _ => Iff.rfl, fun _ _ => Iff.rfl⟩⟩
        obtain ⟨e2⟩ := hcast_iso hs (C.toSortedTerm hcf)
        obtain ⟨e2'⟩ := hcast_iso hs' (C'.toSortedTerm hcf')
        let eC : (hs' ▸ C'.toSortedTerm hcf').toTree.Iso (hs ▸ C.toSortedTerm hcf).toTree :=
          ⟨e2'.toEquiv.symm.trans (e1'.toEquiv.symm.trans
            (eT.toEquiv.symm.trans (e1.toEquiv.trans e2.toEquiv))),
            fun u i v => by
              let u1 : Fin (C'.toSortedTermGate hcf' C'.out).size := e2'.toEquiv.symm u
              let v1 : Fin (C'.toSortedTermGate hcf' C'.out).size := e2'.toEquiv.symm v
              let u2 := e1'.toEquiv.symm u1
              let v2 := e1'.toEquiv.symm v1
              let u3 := eT.toEquiv.symm u2
              let v3 := eT.toEquiv.symm v2
              have a1 := (e2'.map_succ u1 i v1).symm
              simp only [u1, v1, Equiv.apply_symm_apply] at a1
              have a2 := (e1'.map_succ u2 i v2).symm
              simp only [u2, v2, Equiv.apply_symm_apply] at a2
              have a3 := (eT.map_succ u3 i v3).symm
              simp only [u3, v3, Equiv.apply_symm_apply] at a3
              exact a1.trans (a2.trans (a3.trans
                ((e1.map_succ u3 i v3).trans (e2.map_succ (e1.toEquiv u3) i (e1.toEquiv v3))))),
            fun u a => by
              let u1 : Fin (C'.toSortedTermGate hcf' C'.out).size := e2'.toEquiv.symm u
              let u2 := e1'.toEquiv.symm u1
              let u3 := eT.toEquiv.symm u2
              have a1 := (e2'.map_label u1 a).symm
              simp only [u1, Equiv.apply_symm_apply] at a1
              have a2 := (e1'.map_label u2 a).symm
              simp only [u2, Equiv.apply_symm_apply] at a2
              have a3 := (eT.map_label u3 a).symm
              simp only [u3, Equiv.apply_symm_apply] at a3
              exact a1.trans (a2.trans (a3.trans
                ((e1.map_label u3 a).trans (e2.map_label (e1.toEquiv u3) a))))⟩
        have hA := SortedTerm.ancToTermWordInterp_map σ (hs' ▸ C'.toSortedTerm hcf').toTree
          (hs ▸ C.toSortedTerm hcf) eC
        have hB := SortedTerm.ancToTermWordInterp_map σ (hs' ▸ C'.toSortedTerm hcf').toTree
          (hs' ▸ C'.toSortedTerm hcf') ⟨Equiv.refl _, fun _ _ _ => Iff.rfl, fun _ _ => Iff.rfl⟩
        exact hB.2.symm.trans hA.2
      exact hterm_eq)

end SortedCircuit

end CircuitUnfold

end Papers.arxiv_1704_08705
