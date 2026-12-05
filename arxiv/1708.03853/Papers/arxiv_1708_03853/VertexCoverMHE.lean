module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Neeldhara Misra, I. Vinod Reddy, "The
   Parameterized Complexity of Happy Colorings", arXiv:1708.03853v1,
   https://arxiv.org/abs/1708.03853v1. Original paper copyright (c) 2017 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1708_03853.Defs
public import Papers.arxiv_1708_03853.FPTFramework
public import Papers.arxiv_1708_03853.PartMatching
public import Papers.arxiv_1708_03853.Cographs
public import Papers.arxiv_1708_03853.NPCompleteness
public import Papers.arxiv_1708_03853.ModulatorMHE

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Max
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Foundations.Data.List.FoldMax

/-!
# Theorem 2 (MHE): FPT Algorithm Parameterized by Vertex Cover Number

This module formalizes the `MHE` half of Theorem 2 (`\ref{th-vc}`) of Misra–Reddy
(`arXiv:1708.03853`), showing that `MaxHappyEdges` is fixed-parameter tractable when parameterized
by the vertex cover number `x.graph.vertexCoverNum` (with polynomial dependence on `x.numColors`).

## Main results

* `Papers.arxiv_1708_03853.maxHappyEdges_mem_FPT_vertexCover`: Theorem 2 (`MHE` half).

## References

* Neeldhara Misra, I. Vinod Reddy, *The Parameterized Complexity of Happy Colorings*,
  arXiv:1708.03853 (2017), Theorem 2.
-/

namespace Papers.arxiv_1708_03853

open Cslib.Complexity Turing.MultiTapeTM

public section

/-- Maximum happy edges between `X` (partitioned by `code`) and uncolored independent-set vertices
`Iu`. -/
private def mheUncolCrossScore (x : HappyColoringInstance) (X Iu : List ℕ) (code : ℕ) : ℕ :=
  let parts := activeParts X.length code
  (Iu.map fun w => (parts.map fun p => partDeg x.graph X code w p).foldl max 0).sum

private theorem foldl_max_exists_mem {l : List ℕ} (hne : l ≠ []) :
    ∃ a ∈ l, a = l.foldl max 0 := by
  have aux : ∀ (xs : List ℕ) (acc : ℕ),
      (∃ a ∈ xs, a = xs.foldl max acc) ∨ acc = xs.foldl max acc := by
    intro xs
    induction xs with
    | nil => intro acc; exact Or.inr rfl
    | cons y t ih =>
      intro acc
      simp only [List.foldl_cons]
      by_cases h : acc ≤ y
      · rw [Nat.max_eq_right h]
        rcases ih y with ⟨a, ha, heq⟩ | heq
        · exact Or.inl ⟨a, List.mem_cons_of_mem y ha, heq⟩
        · exact Or.inl ⟨y, List.mem_cons_self, heq⟩
      · rw [Nat.max_eq_left (Nat.le_of_not_le h)]
        rcases ih acc with ⟨a, ha, heq⟩ | heq
        · exact Or.inl ⟨a, List.mem_cons_of_mem y ha, heq⟩
        · exact Or.inr heq
  cases l with
  | nil => exact absurd rfl hne
  | cons y t =>
    simp only [List.foldl_cons, Nat.zero_max]
    rcases aux t y with ⟨a, ha, heq⟩ | heq
    · exact ⟨a, List.mem_cons_of_mem y ha, heq⟩
    · exact ⟨y, List.mem_cons_self, heq⟩

private theorem mheUncolCrossScore_upper {x : HappyColoringInstance} {X Iu : List ℕ} {code : ℕ}
    (hd : 0 < X.length) (hX_nodup : X.Nodup) (hIu_nodup : Iu.Nodup)
    (hXV : ∀ u ∈ X, u ∈ x.graph.vertices) (hIuV : ∀ w ∈ Iu, w ∈ x.graph.vertices)
    (hdisj : ∀ u ∈ X, u ∉ Iu)
    (c : {v // v ∈ x.graph.vertices} → Fin x.numColors)
    (φ : ℕ → Fin x.numColors)
    (hφ_at : ∀ i (hi : i < X.length),
      φ (partOf X.length code i) =
        c ⟨X.getD i 0, hXV _ (by rw [list_getD_eq_getElem _ _ _ hi]; exact List.getElem_mem hi)⟩)
    (hφ_inj : ∀ p₁ ∈ activeParts X.length code, ∀ p₂ ∈ activeParts X.length code,
      φ p₁ = φ p₂ → p₁ = p₂) :
    ((happyEdges x.graph.induced c).filter (edgeCross X Iu)).card ≤
      mheUncolCrossScore x X Iu code := by
  classical
  have hpos : 0 < x.numColors := by
    have h0 : X.getD 0 0 ∈ x.graph.vertices :=
      hXV _ (by rw [list_getD_eq_getElem _ _ _ hd]; exact List.getElem_mem hd)
    exact Fin.pos (c ⟨X.getD 0 0, h0⟩)
  let fc : ℕ → Fin x.numColors := fun v =>
    if hv : v ∈ x.graph.vertices then c ⟨v, hv⟩ else ⟨0, hpos⟩
  have hfc : ∀ v (hv : v ∈ x.graph.vertices), fc v = c ⟨v, hv⟩ := fun v hv => by
    simp only [fc, hv, ↓reduceDIte]
  rw [card_edgeCross_eq_sum hd hX_nodup hIu_nodup hXV hIuV hdisj c fc hfc φ
    (fun i hi => by rw [hφ_at i hi, hfc])]
  unfold mheUncolCrossScore
  rw [sum_map_eq_sum_toFinset_nodup hIu_nodup]
  refine Finset.sum_le_sum fun w _ => ?_
  set parts := activeParts X.length code
  by_cases hex : ∃ p ∈ parts.toFinset, φ p = fc w
  · obtain ⟨p₀, hp₀, hφ₀⟩ := hex
    rw [Finset.sum_eq_single p₀]
    · simp only [hφ₀, ↓reduceIte]
      exact List.mem_le_foldl_max (List.mem_map.mpr ⟨p₀, List.mem_toFinset.mp hp₀, rfl⟩)
    · intro p hp hne
      have hne' : φ p ≠ fc w := fun h => hne (hφ_inj p (List.mem_toFinset.mp hp)
        p₀ (List.mem_toFinset.mp hp₀) (h.trans hφ₀.symm))
      simp only [hne', ↓reduceIte]
    · intro hnot; exact absurd hp₀ hnot
  · push Not at hex
    have hzero : (∑ p ∈ parts.toFinset, if φ p = fc w then partDeg x.graph X code w p else 0) =
        0 := Finset.sum_eq_zero fun p hp => by simp only [hex p hp, ↓reduceIte]
    rw [hzero]
    exact Nat.zero_le _

/-- Budgeted `MHE` decider parameterized by vertex cover number. -/
private def tryMHEVC (p : HappyColoringInstance × ℕ) : Option Bool :=
  let x := p.1
  let B := p.2
  if !validPrecolors x then some false
  else
    match findVertexCoverInBudget x.graph B with
    | none => none
    | some X =>
      let d := X.length
      if decide (d = 0) then some (decide (x.target ≤ 0))
      else if decide (B < d ^ d) then none
      else
        let V := x.graph.distinctVertices
        let I := V.filter fun w => !(X.any fun u => decide (u = w))
        let Iu := I.filter fun w => !(x.precolorAt w).isSome
        let Ip := I.filter fun w => (x.precolorAt w).isSome
        some ((List.range (min B (d ^ d))).any fun code =>
          mheCodeValid x X code &&
          decide (x.target ≤ mheXXScore x.graph X code +
            mheUncolCrossScore x X Iu code + mhePreCrossScore x X Ip code))

private theorem happyEdgeCount_split_vc {G : Graph} {X Iu Ip : List ℕ}
    (hcov : ∀ u ∈ G.vertices, ∀ v ∈ G.vertices, G.toSimpleGraph.Adj u v → u ∈ X ∨ v ∈ X)
    (hpartI : ∀ v ∈ G.vertices, v ∉ X → v ∈ Iu ∨ v ∈ Ip)
    (hdisj_XIu : ∀ u ∈ X, u ∉ Iu) (hdisj_XIp : ∀ u ∈ X, u ∉ Ip)
    (hdisj_IuIp : ∀ w ∈ Iu, w ∉ Ip) {α : Type*} (c : {v // v ∈ G.vertices} → α) :
    happyEdgeCount G.induced c =
      ((happyEdges G.induced c).filter (edgeBothIn X)).card +
      ((happyEdges G.induced c).filter (edgeCross X Iu)).card +
      ((happyEdges G.induced c).filter (edgeCross X Ip)).card := by
  classical
  rw [← card_happyEdges]
  have hunion : happyEdges G.induced c =
      ((happyEdges G.induced c).filter (edgeBothIn X)) ∪
      ((happyEdges G.induced c).filter (edgeCross X Iu)) ∪
      ((happyEdges G.induced c).filter (edgeCross X Ip)) := by
    ext s
    simp only [Finset.mem_union, Finset.mem_filter]
    constructor
    · intro hs
      have hedge := (mem_happyEdges.mp hs).1
      induction s using Sym2.ind with
      | _ u v =>
        have hadj : G.toSimpleGraph.Adj u.1 v.1 := Graph.induced_adj.mp hedge
        by_cases hu : u.1 ∈ X <;> by_cases hv : v.1 ∈ X
        · exact Or.inl (Or.inl ⟨hs, ⟨hu, hv⟩⟩)
        · rcases hpartI v.1 v.2 hv with hvI | hvI
          · exact Or.inl (Or.inr ⟨hs, Or.inl ⟨hu, hvI⟩⟩)
          · exact Or.inr ⟨hs, Or.inl ⟨hu, hvI⟩⟩
        · rcases hpartI u.1 u.2 hu with huI | huI
          · exact Or.inl (Or.inr ⟨hs, Or.inr ⟨huI, hv⟩⟩)
          · exact Or.inr ⟨hs, Or.inr ⟨huI, hv⟩⟩
        · rcases hcov u.1 u.2 v.1 v.2 hadj with h | h
          · exact absurd h hu
          · exact absurd h hv
    · rintro ((⟨hs, _⟩ | ⟨hs, _⟩) | ⟨hs, _⟩) <;> exact hs
  have hd1 : Disjoint ((happyEdges G.induced c).filter (edgeBothIn X))
      ((happyEdges G.induced c).filter (edgeCross X Iu)) := by
    rw [Finset.disjoint_left]
    intro s h1 h2
    have ha := (Finset.mem_filter.mp h1).2
    have hb := (Finset.mem_filter.mp h2).2
    induction s using Sym2.ind with
    | _ u v =>
      rcases hb with ⟨_, hv⟩ | ⟨hu, _⟩
      · exact hdisj_XIu v.1 ha.2 hv
      · exact hdisj_XIu u.1 ha.1 hu
  have hd2 : Disjoint (((happyEdges G.induced c).filter (edgeBothIn X)) ∪
      ((happyEdges G.induced c).filter (edgeCross X Iu)))
      ((happyEdges G.induced c).filter (edgeCross X Ip)) := by
    rw [Finset.disjoint_left]
    intro s h1 h2
    have hb := (Finset.mem_filter.mp h2).2
    induction s using Sym2.ind with
    | _ u v =>
      rcases Finset.mem_union.mp h1 with h1a | h1b
      · have ha := (Finset.mem_filter.mp h1a).2
        rcases hb with ⟨_, hv⟩ | ⟨hu, _⟩
        · exact hdisj_XIp v.1 ha.2 hv
        · exact hdisj_XIp u.1 ha.1 hu
      · have ha := (Finset.mem_filter.mp h1b).2
        rcases ha with ⟨huX, hvIu⟩ | ⟨huIu, hvX⟩ <;> rcases hb with ⟨huX', hvIp⟩ | ⟨huIp, hvX'⟩
        · exact hdisj_IuIp v.1 hvIu hvIp
        · exact hdisj_XIp u.1 huX huIp
        · exact hdisj_XIu u.1 huX' huIu
        · exact hdisj_IuIp u.1 huIu huIp
  calc (happyEdges G.induced c).card
      = (((happyEdges G.induced c).filter (edgeBothIn X)) ∪
          ((happyEdges G.induced c).filter (edgeCross X Iu)) ∪
          ((happyEdges G.induced c).filter (edgeCross X Ip))).card := congrArg Finset.card hunion
    _ = ((happyEdges G.induced c).filter (edgeBothIn X)).card +
        ((happyEdges G.induced c).filter (edgeCross X Iu)).card +
        ((happyEdges G.induced c).filter (edgeCross X Ip)).card := by
      rw [Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1]

private theorem tryMHEVC_sound (x : HappyColoringInstance) (B : ℕ) (b : Bool)
    (hb : tryMHEVC (x, B) = some b) : b = true ↔ x ∈ MaxHappyEdges := by
  classical
  unfold tryMHEVC at hb
  dsimp only at hb
  cases hvp : validPrecolors x with
  | false =>
    simp only [hvp, Bool.not_false, ↓reduceIte, Option.some.injEq] at hb
    subst hb
    simp only [Bool.false_eq_true, false_iff]
    rintro ⟨c, hext, _⟩
    have htrue : validPrecolors x = true := (validPrecolors_eq_true_iff x).mpr ⟨fun hne => by
      cases hvs : x.graph.vertices with
      | nil => exact absurd hvs hne
      | cons v _ => exact Fin.pos (c ⟨v, hvs ▸ List.mem_cons_self⟩),
      fun v hv col hpc => by rw [← hext ⟨v, hv⟩ col hpc]; exact (c ⟨v, hv⟩).2⟩
    rw [hvp] at htrue; cases htrue
  | true =>
    simp only [hvp, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hb
    cases hfc : findVertexCoverInBudget x.graph B with
    | none => rw [hfc] at hb; cases hb
    | some X =>
      rw [hfc] at hb
      dsimp only at hb
      obtain ⟨hX_nodup, hXV, hcov⟩ := findVertexCoverInBudget_sound hfc
      by_cases hd0 : X.length = 0
      · have hXnil : X = [] := List.eq_nil_of_length_eq_zero hd0
        have hb' : b = decide (x.target ≤ 0) := by
          simpa only [hd0, decide_true, ↓reduceIte, Option.some.injEq] using hb.symm
        rw [hb', decide_eq_true_eq]
        have hnoedge : ∀ u v : {v // v ∈ x.graph.vertices}, ¬ x.graph.induced.Adj u v := by
          intro u v hadj
          rcases hcov u.1 u.2 v.1 v.2 (Graph.induced_adj.mp hadj) with h | h <;>
            rw [hXnil] at h <;> cases h
        constructor
        · intro ht
          have ht0 : x.target = 0 := Nat.eq_zero_of_le_zero ht
          have hvp' := (validPrecolors_eq_true_iff x).mp hvp
          by_cases hVnil : x.graph.vertices = []
          · have hempty : ∀ v : {v // v ∈ x.graph.vertices}, False := fun ⟨_, hv⟩ => by
              rw [hVnil] at hv; cases hv
            exact ⟨fun v => (hempty v).elim, fun v => (hempty v).elim, by omega⟩
          · have hpos : 0 < x.numColors := hvp'.1 hVnil
            let c : {v // v ∈ x.graph.vertices} → Fin x.numColors := fun v =>
              match hpc : x.precolorAt v.1 with
              | none => ⟨0, hpos⟩
              | some col => ⟨col, hvp'.2 v.1 v.2 col hpc⟩
            refine ⟨c, fun v col hpc => ?_, by omega⟩
            dsimp only [c]
            split
            · rename_i h; rw [h] at hpc; cases hpc
            · rename_i col' h; rw [h] at hpc; exact Option.some.inj hpc
        · rintro ⟨c, _, hcnt⟩
          have h0 : happyEdgeCount x.graph.induced c = 0 := by
            rw [← card_happyEdges]
            refine Finset.card_eq_zero.mpr (Finset.eq_empty_iff_forall_notMem.mpr fun s hs => ?_)
            induction s using Sym2.ind with
            | _ u v => exact hnoedge u v (isHappyEdge_mk_iff.mp (mem_happyEdges.mp hs)).1
          omega
      · have hd : 0 < X.length := Nat.pos_of_ne_zero hd0
        simp only [hd0, decide_false, Bool.false_eq_true, ↓reduceIte] at hb
        by_cases hB : B < X.length ^ X.length
        · simp only [hB, decide_true, ↓reduceIte] at hb; cases hb
        · have hBge : X.length ^ X.length ≤ B := Nat.le_of_not_lt hB
          have hmin : min B (X.length ^ X.length) = X.length ^ X.length := Nat.min_eq_right hBge
          simp only [hB, decide_false, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hb
          set V := x.graph.distinctVertices
          set I := V.filter fun w => !(X.any fun u => decide (u = w))
          set Iu := I.filter fun w => !(x.precolorAt w).isSome
          set Ip := I.filter fun w => (x.precolorAt w).isSome
          have hIu_nodup : Iu.Nodup := ((x.graph.nodup_distinctVertices.filter _).filter _)
          have hIp_nodup : Ip.Nodup := ((x.graph.nodup_distinctVertices.filter _).filter _)
          have hIV : ∀ w ∈ I, w ∈ x.graph.vertices := fun w hw =>
            Graph.mem_distinctVertices.mp (List.mem_filter.mp hw).1
          have hIuV : ∀ w ∈ Iu, w ∈ x.graph.vertices := fun w hw => hIV w (List.mem_filter.mp hw).1
          have hIpV : ∀ w ∈ Ip, w ∈ x.graph.vertices := fun w hw => hIV w (List.mem_filter.mp hw).1
          have hdisj_XI : ∀ u ∈ X, u ∉ I := fun u hu hI => by
            have h := (List.mem_filter.mp hI).2
            have hany : X.any (fun a => decide (a = u)) = true :=
              List.any_eq_true.mpr ⟨u, hu, decide_eq_true rfl⟩
            simp [hany] at h
          have hdisj_XIu : ∀ u ∈ X, u ∉ Iu := fun u hu h => hdisj_XI u hu (List.mem_filter.mp h).1
          have hdisj_XIp : ∀ u ∈ X, u ∉ Ip := fun u hu h => hdisj_XI u hu (List.mem_filter.mp h).1
          have hdisj_IuIp : ∀ w ∈ Iu, w ∉ Ip := fun w h1 h2 => by
            have ha := (List.mem_filter.mp h1).2
            have hb' := (List.mem_filter.mp h2).2
            simp [hb'] at ha
          have hpartI : ∀ v ∈ x.graph.vertices, v ∉ X → v ∈ Iu ∨ v ∈ Ip := fun v hv hvX => by
            have hvI : v ∈ I := by
              rw [List.mem_filter]
              refine ⟨Graph.mem_distinctVertices.mpr hv, ?_⟩
              simp only [Bool.not_eq_true', List.any_eq_false, decide_eq_true_eq]
              intro u hu heq; exact hvX (heq ▸ hu)
            cases hpc : (x.precolorAt v).isSome with
            | false => exact Or.inl (List.mem_filter.mpr ⟨hvI, by simp [hpc]⟩)
            | true => exact Or.inr (List.mem_filter.mpr ⟨hvI, hpc⟩)
          have hIp_pre : ∀ w ∈ Ip, (x.precolorAt w).isSome = true := fun w hw =>
            (List.mem_filter.mp hw).2
          have hb_iff : b = true ↔ ∃ code < X.length ^ X.length,
              mheCodeValid x X code = true ∧
              x.target ≤ mheXXScore x.graph X code +
                mheUncolCrossScore x X Iu code + mhePreCrossScore x X Ip code := by
            rw [← hb, List.any_eq_true]
            simp only [List.mem_range, hmin, Bool.and_eq_true, decide_eq_true_eq]
          rw [hb_iff]
          constructor
          · rintro ⟨code, _, hcode_ok, htarget⟩
            obtain ⟨φ, hφ_inj, hφ_pre, hφ_sum⟩ :=
              mhePreCrossScore_attain hd hIp_nodup hXV hIpV hvp hIp_pre hcode_ok
            have hvp' := (validPrecolors_eq_true_iff x).mp hvp
            have hℓpos : 0 < x.numColors := by
              apply hvp'.1
              intro hnil
              have h0 := hXV (X.getD 0 0)
                (by rw [list_getD_eq_getElem _ _ _ hd]; exact List.getElem_mem hd)
              rw [hnil] at h0; cases h0
            set parts := activeParts X.length code
            have hparts_ne : parts ≠ [] :=
              List.ne_nil_of_length_pos (length_activeParts_pos hd code)
            let bestPart : ℕ → ℕ := fun w =>
              let mval := (parts.map fun p => partDeg x.graph X code w p).foldl max 0
              (parts.filter fun p => decide (partDeg x.graph X code w p = mval)).headD 0
            have hbest : ∀ w, bestPart w ∈ parts ∧
                partDeg x.graph X code w (bestPart w) =
                  (parts.map fun p => partDeg x.graph X code w p).foldl max 0 := by
              intro w
              have hne : (parts.map fun p => partDeg x.graph X code w p) ≠ [] := by
                simp [hparts_ne]
              obtain ⟨mval, hm_mem, hm_eq⟩ := foldl_max_exists_mem hne
              obtain ⟨p₀, hp₀, hp₀_eq⟩ := List.mem_map.mp hm_mem
              set filt := parts.filter fun p =>
                decide (partDeg x.graph X code w p =
                  (parts.map fun p => partDeg x.graph X code w p).foldl max 0)
              have hp₀_filt : p₀ ∈ filt :=
                List.mem_filter.mpr ⟨hp₀, decide_eq_true (hp₀_eq.trans hm_eq)⟩
              have hhead_mem : filt.headD 0 ∈ filt := by
                cases hf : filt with
                | nil => rw [hf] at hp₀_filt; cases hp₀_filt
                | cons a t => simp
              have hf' := List.mem_filter.mp hhead_mem
              exact ⟨hf'.1, of_decide_eq_true hf'.2⟩
            let fc : ℕ → Fin x.numColors := fun v =>
              if v ∈ X then φ (partOf X.length code (X.idxOf v))
              else
                match x.precolorAt v with
                | some col =>
                  if hlt : col < x.numColors then ⟨col, hlt⟩ else ⟨0, hℓpos⟩
                | none => φ (bestPart v)
            let c : {v // v ∈ x.graph.vertices} → Fin x.numColors := fun v => fc v.1
            have hfc_X : ∀ i (hi : i < X.length), fc (X.getD i 0) = φ (partOf X.length code i) := by
              intro i hi
              have hmem : X.getD i 0 ∈ X := by
                rw [list_getD_eq_getElem _ _ _ hi]; exact List.getElem_mem hi
              have hidx : X.idxOf (X.getD i 0) = i := by
                rw [list_getD_eq_getElem _ _ _ hi]
                exact List.Nodup.idxOf_getElem hX_nodup i hi
              simp only [fc, hmem, ↓reduceIte, hidx]
            have hcode_c : ∀ i (hi : i < X.length) j (hj : j < X.length),
                partOf X.length code i = partOf X.length code j ↔
                  c ⟨X.getD i 0, hXV _ (by
                    rw [list_getD_eq_getElem _ _ _ hi]; exact List.getElem_mem hi)⟩ =
                  c ⟨X.getD j 0, hXV _ (by
                    rw [list_getD_eq_getElem _ _ _ hj]; exact List.getElem_mem hj)⟩ := by
              intro i hi j hj
              change partOf X.length code i = partOf X.length code j ↔
                fc (X.getD i 0) = fc (X.getD j 0)
              rw [hfc_X i hi, hfc_X j hj]
              exact ⟨fun h => congrArg φ h, fun h =>
                hφ_inj _ ((mem_activeParts_iff hd).mpr ⟨i, hi, rfl⟩)
                  _ ((mem_activeParts_iff hd).mpr ⟨j, hj, rfl⟩) h⟩
            have hext : x.ExtendsPrecoloring c := by
              intro v col hpc
              change (fc v.1).1 = col
              by_cases hvX : v.1 ∈ X
              · obtain ⟨i, hi, hXi⟩ := List.mem_iff_getElem.mp hvX
                have hget : X.getD i 0 = v.1 := by rw [list_getD_eq_getElem _ _ _ hi, hXi]
                rw [← hget, hfc_X i hi]
                exact hφ_pre i hi col (hget ▸ hpc)
              · have hlt : col < x.numColors := hvp'.2 v.1 v.2 col hpc
                simp only [fc, hvX, ↓reduceIte, hpc, hlt, ↓reduceDIte]
            refine ⟨c, hext, ?_⟩
            rw [happyEdgeCount_split_vc hcov hpartI hdisj_XIu hdisj_XIp hdisj_IuIp c]
            rw [← mheXXScore_eq_card hX_nodup hXV c hcode_c]
            rw [mhePreCrossScore_eq_sum_parts hd hX_nodup hIp_nodup hXV hIpV hdisj_XIp hIp_pre
              c hext φ (fun i hi => (hfc_X i hi).symm), hφ_sum]
            have huncol : ((happyEdges x.graph.induced c).filter (edgeCross X Iu)).card =
                mheUncolCrossScore x X Iu code := by
              rw [card_edgeCross_eq_sum hd hX_nodup hIu_nodup hXV hIuV hdisj_XIu c fc
                (fun _ _ => rfl) φ (fun i hi => (hfc_X i hi).symm)]
              unfold mheUncolCrossScore
              rw [sum_map_eq_sum_toFinset_nodup hIu_nodup]
              refine Finset.sum_congr rfl fun w hw => ?_
              have hwIu : w ∈ Iu := List.mem_toFinset.mp hw
              have hwX : w ∉ X := fun h => hdisj_XIu w h hwIu
              have hpc : x.precolorAt w = none := by
                have h := (List.mem_filter.mp hwIu).2
                cases hp : x.precolorAt w with
                | none => rfl
                | some _ => simp [hp] at h
              have hfcw : fc w = φ (bestPart w) := by
                simp only [fc, hwX, ↓reduceIte, hpc]
              have hbp := hbest w
              rw [Finset.sum_eq_single (bestPart w)]
              · simp only [hfcw, ↓reduceIte, hbp.2, parts]
              · intro p hp hne
                have hne' : φ p ≠ fc w := fun h => hne (hφ_inj p (List.mem_toFinset.mp hp)
                  (bestPart w) hbp.1 (h.trans hfcw))
                simp only [hne', ↓reduceIte]
              · intro hnot; exact absurd (List.mem_toFinset.mpr hbp.1) hnot
            rw [huncol]
            exact htarget
          · rintro ⟨c, hext, hcnt⟩
            have hℓpos : 0 < x.numColors := by
              have h0 := hXV (X.getD 0 0)
                (by rw [list_getD_eq_getElem _ _ _ hd]; exact List.getElem_mem hd)
              exact Fin.pos (c ⟨X.getD 0 0, h0⟩)
            let fc : ℕ → Fin x.numColors := fun v =>
              if hv : v ∈ x.graph.vertices then c ⟨v, hv⟩ else ⟨0, hℓpos⟩
            obtain ⟨code, hcode_lt, hcode_eq⟩ := exists_code_for_coloring hd fc
            have hcode_c : ∀ i (hi : i < X.length) j (hj : j < X.length),
                partOf X.length code i = partOf X.length code j ↔
                  c ⟨X.getD i 0, hXV _ (by
                    rw [list_getD_eq_getElem _ _ _ hi]; exact List.getElem_mem hi)⟩ =
                  c ⟨X.getD j 0, hXV _ (by
                    rw [list_getD_eq_getElem _ _ _ hj]; exact List.getElem_mem hj)⟩ := by
              intro i hi j hj
              have h1 := hXV (X.getD i 0)
                (by rw [list_getD_eq_getElem _ _ _ hi]; exact List.getElem_mem hi)
              have h2 := hXV (X.getD j 0)
                (by rw [list_getD_eq_getElem _ _ _ hj]; exact List.getElem_mem hj)
              simpa only [fc, h1, h2, ↓reduceDIte] using hcode_eq i hi j hj
            obtain ⟨hvalid_code, φ, hφ_at, hφ_inj, hφ_fix⟩ :=
              mheCodeValid_of_coloring hd hXV c hext hcode_c
            refine ⟨code, hcode_lt, hvalid_code, ?_⟩
            rw [happyEdgeCount_split_vc hcov hpartI hdisj_XIu hdisj_XIp hdisj_IuIp c] at hcnt
            rw [← mheXXScore_eq_card hX_nodup hXV c hcode_c] at hcnt
            have hu_le := mheUncolCrossScore_upper hd hX_nodup hIu_nodup hXV hIuV hdisj_XIu
              c φ hφ_at hφ_inj
            have hp_le := mhePreCrossScore_upper hd hX_nodup hIp_nodup hXV hIpV hdisj_XIp
              hvp hIp_pre c hext φ hφ_at hφ_inj hφ_fix
            omega

private theorem tryMHEVC_complete (x : HappyColoringInstance) :
    ∃ B ≤ max (2 ^ x.graph.vertexCoverNum) (x.graph.vertexCoverNum ^ x.graph.vertexCoverNum),
      (tryMHEVC (x, B)).isSome = true := by
  set τ := x.graph.vertexCoverNum
  set B := max (2 ^ τ) (τ ^ τ)
  refine ⟨B, le_rfl, ?_⟩
  unfold tryMHEVC
  dsimp only
  cases hvp : validPrecolors x with
  | false => simp
  | true =>
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    obtain ⟨X, hX, hXlen⟩ :=
      findVertexCoverInBudget_complete (G := x.graph) (B := B) (le_max_left _ _)
    rw [hX]
    dsimp only
    by_cases hd0 : X.length = 0
    · simp [hd0]
    · have hpow : X.length ^ X.length ≤ τ ^ τ := by
        calc X.length ^ X.length ≤ τ ^ X.length := Nat.pow_le_pow_left hXlen _
          _ ≤ τ ^ τ := Nat.pow_le_pow_right (by omega) hXlen
      have hnotlt : ¬ B < X.length ^ X.length := by
        have : τ ^ τ ≤ B := le_max_right _ _
        omega
      simp [hd0, hnotlt]

private theorem computableInPolyTime_mheUncolCrossScore :
    ComputableInPolyTime
      (fun q : ((HappyColoringInstance × List ℕ) × List ℕ) × ℕ =>
        mheUncolCrossScore q.1.1.1 q.1.1.2 q.1.2 q.2)
      (encPair (encPair (encPair encHappyColoringInstance (encList encNat)) (encList encNat))
        encNat)
      encNat := by
  unfold mheUncolCrossScore
  let encQ := encPair (encPair (encPair encHappyColoringInstance (encList encNat))
    (encList encNat)) encNat
  have hx : ComputableInPolyTime
      (fun q : ((HappyColoringInstance × List ℕ) × List ℕ) × ℕ => q.1.1.1)
      encQ encHappyColoringInstance :=
    (ComputableInPolyTime.fst _ _).comp
      ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _))
  have hX : ComputableInPolyTime
      (fun q : ((HappyColoringInstance × List ℕ) × List ℕ) × ℕ => q.1.1.2)
      encQ (encList encNat) :=
    (ComputableInPolyTime.snd _ _).comp
      ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _))
  have hIu : ComputableInPolyTime
      (fun q : ((HappyColoringInstance × List ℕ) × List ℕ) × ℕ => q.1.2)
      encQ (encList encNat) :=
    (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)
  have hcode : ComputableInPolyTime
      (fun q : ((HappyColoringInstance × List ℕ) × List ℕ) × ℕ => q.2) encQ encNat :=
    ComputableInPolyTime.snd _ _
  have hdU := (ComputableInPolyTime.length_list encNat).comp hX
  have hparts := computableInPolyTime_activeParts.comp (hdU.prod hcode)
  refine ComputableInPolyTime.binary_sum.comp (ComputableInPolyTime.mapWithInput hIu ?_)
  refine ComputableInPolyTime.unary_to_binary.comp
    ((ComputableInPolyTime.unary_foldl_max 0).comp
      (ComputableInPolyTime.mapWithInput (hparts.comp (ComputableInPolyTime.fst _ _)) ?_))
  let encS := encPair (encPair encQ encNat) encUnary
  have hq : ComputableInPolyTime
      (fun s : ((((HappyColoringInstance × List ℕ) × List ℕ) × ℕ) × ℕ) × ℕ => s.1.1) encS encQ :=
    (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)
  have hw : ComputableInPolyTime
      (fun s : ((((HappyColoringInstance × List ℕ) × List ℕ) × ℕ) × ℕ) × ℕ => s.1.2)
      encS encNat :=
    (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)
  have hp : ComputableInPolyTime
      (fun s : ((((HappyColoringInstance × List ℕ) × List ℕ) × ℕ) × ℕ) × ℕ => s.2)
      encS encUnary :=
    ComputableInPolyTime.snd _ _
  have hG := computableInPolyTime_graph.comp (hx.comp hq)
  exact computableInPolyTime_partDeg.comp
    (((hG.prod (hX.comp hq)).prod (hcode.comp hq)).prod (hw.prod hp))

private theorem computableInPolyTime_tryMHEVC :
    ComputableInPolyTime tryMHEVC (encPair encHappyColoringInstance encUnary)
      (encOption encBool) := by
  unfold tryMHEVC
  let encP := encPair encHappyColoringInstance encUnary
  have hx : ComputableInPolyTime (fun p : HappyColoringInstance × ℕ => p.1)
      encP encHappyColoringInstance := ComputableInPolyTime.fst _ _
  have hB : ComputableInPolyTime (fun p : HappyColoringInstance × ℕ => p.2)
      encP encUnary := ComputableInPolyTime.snd _ _
  have hvp := computableInPolyTime_validPrecolors.comp hx
  have hvc : ComputableInPolyTime
      (fun p : HappyColoringInstance × ℕ => findVertexCoverInBudget p.1.graph p.2)
      encP (encOption (encList encNat)) :=
    computableInPolyTime_findVertexCoverInBudget.comp
      ((computableInPolyTime_graph.comp hx).prod hB)
  refine ComputableInPolyTime.ite (ComputableInPolyTime.bool_not.comp hvp)
    (ComputableInPolyTime.const (some false)) ?_
  have hbranch : ComputableInPolyTime
      (fun q : (HappyColoringInstance × ℕ) × List ℕ =>
        let x := q.1.1
        let B := q.1.2
        let X := q.2
        let d := X.length
        if decide (d = 0) then some (decide (x.target ≤ 0))
        else if decide (B < d ^ d) then none
        else
          let V := x.graph.distinctVertices
          let I := V.filter fun w => !(X.any fun u => decide (u = w))
          let Iu := I.filter fun w => !(x.precolorAt w).isSome
          let Ip := I.filter fun w => (x.precolorAt w).isSome
          some ((List.range (min B (d ^ d))).any fun code =>
            mheCodeValid x X code &&
            decide (x.target ≤ mheXXScore x.graph X code +
              mheUncolCrossScore x X Iu code + mhePreCrossScore x X Ip code)))
      (encPair encP (encList encNat)) (encOption encBool) := by
    let encQ := encPair encP (encList encNat)
    have hx' : ComputableInPolyTime (fun q : (HappyColoringInstance × ℕ) × List ℕ => q.1.1)
        encQ encHappyColoringInstance :=
      (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)
    have hB' : ComputableInPolyTime (fun q : (HappyColoringInstance × ℕ) × List ℕ => q.1.2)
        encQ encUnary :=
      (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)
    have hX' : ComputableInPolyTime (fun q : (HappyColoringInstance × ℕ) × List ℕ => q.2)
        encQ (encList encNat) :=
      ComputableInPolyTime.snd _ _
    have hdU := (ComputableInPolyTime.length_list encNat).comp hX'
    have hdB := ComputableInPolyTime.unary_to_binary.comp hdU
    have hd0 : ComputableInPolyTime
        (fun q : (HappyColoringInstance × ℕ) × List ℕ => decide (q.2.length = 0)) encQ encBool :=
      ComputableInPolyTime.decide_eq' hdB (ComputableInPolyTime.const 0)
    have ht0 := ComputableInPolyTime.binary_le.comp
      ((computableInPolyTime_target.comp hx').prod (ComputableInPolyTime.const 0))
    have hdd := ComputableInPolyTime.binary_pow' hdB hdU
    have hBlt := ComputableInPolyTime.binary_lt.comp
      ((ComputableInPolyTime.unary_to_binary.comp hB').prod hdd)
    refine ComputableInPolyTime.ite hd0 ((ComputableInPolyTime.optionSome _).comp ht0)
      (ComputableInPolyTime.ite hBlt (ComputableInPolyTime.const none) ?_)
    have hV := Graph.computableInPolyTime_distinctVertices.comp
      (computableInPolyTime_graph.comp hx')
    have hI : ComputableInPolyTime
        (fun q : (HappyColoringInstance × ℕ) × List ℕ =>
          q.1.1.graph.distinctVertices.filter fun w => !(q.2.any fun u => decide (u = w)))
        encQ (encList encNat) := by
      refine ComputableInPolyTime.filterWithInput hV ?_
      refine ComputableInPolyTime.bool_not.comp
        (ComputableInPolyTime.anyWithInput (hX'.comp (ComputableInPolyTime.fst _ _)) ?_)
      exact ComputableInPolyTime.decide_eq' (ComputableInPolyTime.snd _ _)
        ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _))
    have hIu : ComputableInPolyTime
        (fun q : (HappyColoringInstance × ℕ) × List ℕ =>
          (q.1.1.graph.distinctVertices.filter fun w => !(q.2.any fun u => decide (u = w))).filter
            fun w => !(q.1.1.precolorAt w).isSome) encQ (encList encNat) := by
      refine ComputableInPolyTime.filterWithInput hI ?_
      exact ComputableInPolyTime.bool_not.comp (ComputableInPolyTime.optionIsSome (encB := encNat)
        (computableInPolyTime_precolorAt.comp
          ((hx'.comp (ComputableInPolyTime.fst _ _)).prod (ComputableInPolyTime.snd _ _))))
    have hIp : ComputableInPolyTime
        (fun q : (HappyColoringInstance × ℕ) × List ℕ =>
          (q.1.1.graph.distinctVertices.filter fun w => !(q.2.any fun u => decide (u = w))).filter
            fun w => (q.1.1.precolorAt w).isSome) encQ (encList encNat) := by
      refine ComputableInPolyTime.filterWithInput hI ?_
      exact ComputableInPolyTime.optionIsSome (encB := encNat)
        (computableInPolyTime_precolorAt.comp
          ((hx'.comp (ComputableInPolyTime.fst _ _)).prod (ComputableInPolyTime.snd _ _)))
    have hrng : ComputableInPolyTime
        (fun q : (HappyColoringInstance × ℕ) × List ℕ =>
          List.range (min q.1.2 (q.2.length ^ q.2.length))) encQ (encList encNat) :=
      ((ComputableInPolyTime.map ComputableInPolyTime.unary_to_binary).comp
        (ComputableInPolyTime.range.comp
          (ComputableInPolyTime.binary_min_unary' hB' hdd))).of_enc_eq
        fun _ => by simp
    refine (ComputableInPolyTime.optionSome _).comp (ComputableInPolyTime.anyWithInput hrng ?_)
    let encR := encPair encQ encNat
    have hq : ComputableInPolyTime
        (fun r : ((HappyColoringInstance × ℕ) × List ℕ) × ℕ => r.1) encR encQ :=
      ComputableInPolyTime.fst _ _
    have hcode : ComputableInPolyTime
        (fun r : ((HappyColoringInstance × ℕ) × List ℕ) × ℕ => r.2) encR encNat :=
      ComputableInPolyTime.snd _ _
    have hval := (computableInPolyTime_mheCodeValid.comp
      (((hx'.comp hq).prod (hX'.comp hq)).prod hcode)).of_enc_eq fun _ => rfl
    have hxx := (computableInPolyTime_mheXXScore.comp
      (((computableInPolyTime_graph.comp (hx'.comp hq)).prod (hX'.comp hq)).prod hcode)).of_enc_eq
      fun _ => rfl
    have hun := (computableInPolyTime_mheUncolCrossScore.comp
      ((((hx'.comp hq).prod (hX'.comp hq)).prod (hIu.comp hq)).prod hcode)).of_enc_eq fun _ => rfl
    have hpr := (computableInPolyTime_mhePreCrossScore.comp
      ((((hx'.comp hq).prod (hX'.comp hq)).prod (hIp.comp hq)).prod hcode)).of_enc_eq fun _ => rfl
    have htot := ComputableInPolyTime.binary_add' (ComputableInPolyTime.binary_add' hxx hun) hpr
    exact (ComputableInPolyTime.bool_and' hval
      (ComputableInPolyTime.binary_le.comp
        ((computableInPolyTime_target.comp (hx'.comp hq)).prod htot))).of_enc_eq fun _ => rfl
  exact (ComputableInPolyTime.optionElimWithInput hvc (ComputableInPolyTime.const none)
    hbranch).of_enc_eq fun p => by
      cases findVertexCoverInBudget p.1.graph p.2 <;> rfl

/-- **Theorem 2 (`MHE` half, Misra–Reddy `arXiv:1708.03853`, Theorem `\ref{th-vc}`)**:
`MaxHappyEdges` is fixed-parameter tractable when parameterized by the vertex cover number
`x.graph.vertexCoverNum` (with polynomial dependence on the number of colors `x.numColors`). -/
theorem maxHappyEdges_mem_FPT_vertexCover :
    MaxHappyEdges ∈ FPT encHappyColoringInstance fun x => x.graph.vertexCoverNum :=
  mem_FPT_of_polyTime_unaryBudget (tryBudget := tryMHEVC)
    computableInPolyTime_tryMHEVC tryMHEVC_sound
    ⟨fun τ => max (2 ^ τ) (τ ^ τ), tryMHEVC_complete⟩

end

end Papers.arxiv_1708_03853
