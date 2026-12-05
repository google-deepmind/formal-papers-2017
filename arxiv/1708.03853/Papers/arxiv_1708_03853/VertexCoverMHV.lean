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
public import Papers.arxiv_1708_03853.VertexCoverMHVHelpers

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option

/-!
# Theorem 2 (MHV): FPT Algorithm Parameterized by Vertex Cover Number

This module formalizes the `MHV` half of Theorem 2 (`\ref{th-vc}`) of Misra–Reddy
(`arXiv:1708.03853`), showing that `MaxHappyVertices` is fixed-parameter tractable when
parameterized by the vertex cover number `x.graph.vertexCoverNum` (with polynomial dependence on
`x.numColors`).

## Main results

* `Papers.arxiv_1708_03853.maxHappyVertices_mem_FPT_vertexCover`: Theorem 2 (`MHV` half).

## References

* Neeldhara Misra, I. Vinod Reddy, *The Parameterized Complexity of Happy Colorings*,
  arXiv:1708.03853 (2017), Theorem 2.
-/

namespace Papers.arxiv_1708_03853

open Cslib.Complexity Turing.MultiTapeTM

public section

/-! ### 1. Behavior validity, score, and budgeted decider -/

/-- Validity conditions `(\star)` for a behavior `(code, mask)` on vertex cover `X`. -/
private def mhvCodeValid (x : HappyColoringInstance) (X I : List ℕ)
    (code mask : ℕ) : Bool :=
  let d := X.length
  let parts := activeParts d code
  decide (parts.length ≤ x.numColors) &&
  ((List.range d).all fun i =>
    !bitAt mask i ||
    (List.range d).all fun j =>
      !x.graph.adjBool (X.getD i 0) (X.getD j 0) ||
      decide (partOf d code j = partOf d code i)) &&
  (I.all fun w =>
    (List.range d).all fun i =>
      (List.range d).all fun j =>
        !(bitAt mask i && bitAt mask j &&
          x.graph.adjBool w (X.getD i 0) && x.graph.adjBool w (X.getD j 0)) ||
        decide (partOf d code i = partOf d code j)) &&
  (parts.all fun p =>
    (mhvPartPrecolors x X I code mask p).all fun col =>
      decide (mhvForced x X I code mask p = some col)) &&
  (parts.all fun p₁ => parts.all fun p₂ =>
    decide (p₁ = p₂) ||
    match mhvForced x X I code mask p₁, mhvForced x X I code mask p₂ with
    | some c₁, some c₂ => decide (c₁ ≠ c₂)
    | _, _ => true)

/-- Total happy-vertex score for a valid behavior `(code, mask)` on vertex cover `X`. -/
private def mhvCodeScore (x : HappyColoringInstance) (X I Iu Ip : List ℕ)
    (code mask : ℕ) : ℕ :=
  let scoreY := ((List.range X.length).filter fun i => bitAt mask i).length
  let scoreIu := (Iu.filter fun w => decide ((nbrParts x.graph X code w).length ≤ 1)).length
  let scoreIpIso := (Ip.filter fun w => (nbrParts x.graph X code w).isEmpty).length
  scoreY + scoreIu + scoreIpIso + mhvIpScore x X I Ip code mask

/-- Budgeted `MHV` decider parameterized by vertex cover number. -/
private def tryMHVVC (p : HappyColoringInstance × ℕ) : Option Bool :=
  let x := p.1
  let B := p.2
  if !validPrecolors x then some false
  else
    match findVertexCoverInBudget x.graph B with
    | none => none
    | some X =>
      let d := X.length
      let V := x.graph.distinctVertices
      if decide (d = 0) then some (decide (x.target ≤ V.length))
      else if decide (B < d ^ d * 2 ^ d) then none
      else
        let I := V.filter fun w => !(X.any fun u => decide (u = w))
        let Iu := I.filter fun w => !(x.precolorAt w).isSome
        let Ip := I.filter fun w => (x.precolorAt w).isSome
        let pow2 := 2 ^ d
        some ((List.range (min B (d ^ d * pow2))).any fun idx =>
          let code := idx / pow2
          let mask := idx % pow2
          mhvCodeValid x X I code mask &&
          decide (x.target ≤ mhvCodeScore x X I Iu Ip code mask))

/-! ### 2. Mathematical soundness and completeness -/

private theorem tryMHVVC_sound (x : HappyColoringInstance) (B : ℕ) (b : Bool)
    (hb : tryMHVVC (x, B) = some b) : b = true ↔ x ∈ MaxHappyVertices := by
  classical
  unfold tryMHVVC at hb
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
      have hvp' := (validPrecolors_eq_true_iff x).mp hvp
      by_cases hd0 : X.length = 0
      · have hXnil : X = [] := List.eq_nil_of_length_eq_zero hd0
        have hb' : b = decide (x.target ≤ x.graph.distinctVertices.length) := by
          simpa only [hd0, decide_true, ↓reduceIte, Option.some.injEq] using hb.symm
        rw [hb', decide_eq_true_eq]
        have hnoedge : ∀ u v : {v // v ∈ x.graph.vertices}, ¬ x.graph.induced.Adj u v := by
          intro u v hadj
          rcases hcov u.1 u.2 v.1 v.2 (Graph.induced_adj.mp hadj) with h | h <;>
            rw [hXnil] at h <;> cases h
        have hcardV : Fintype.card {v // v ∈ x.graph.vertices} = x.graph.distinctVertices.length :=
          (Graph.card_vertexSubtype x.graph).trans (Graph.length_distinctVertices x.graph).symm
        constructor
        · intro ht
          by_cases hVnil : x.graph.vertices = []
          · have hempty : ∀ v : {v // v ∈ x.graph.vertices}, False := fun ⟨_, hv⟩ => by
              rw [hVnil] at hv; cases hv
            have hlen0 : x.graph.distinctVertices.length = 0 := by
              rw [← hcardV]
              exact Fintype.card_eq_zero_iff.mpr ⟨hempty⟩
            exact ⟨fun v => (hempty v).elim, fun v => (hempty v).elim, by omega⟩
          · have hpos : 0 < x.numColors := hvp'.1 hVnil
            let c : {v // v ∈ x.graph.vertices} → Fin x.numColors := fun v =>
              match hpc : x.precolorAt v.1 with
              | none => ⟨0, hpos⟩
              | some col => ⟨col, hvp'.2 v.1 v.2 col hpc⟩
            refine ⟨c, fun v col hpc => ?_, ?_⟩
            · dsimp only [c]
              split
              · rename_i h; rw [h] at hpc; cases hpc
              · rename_i col' h; rw [h] at hpc; exact Option.some.inj hpc
            have hall : happyVertices x.graph.induced c = Finset.univ := by
              ext v; simp only [mem_happyVertices, Finset.mem_univ, iff_true]
              intro u hadj; exact absurd hadj (hnoedge v u)
            rw [← card_happyVertices, hall, Finset.card_univ, hcardV]
            exact ht
        · rintro ⟨c, _, hcnt⟩
          have hle := happyVertexCount_le_card x.graph.induced c
          omega
      · have hd : 0 < X.length := Nat.pos_of_ne_zero hd0
        have hℓpos : 0 < x.numColors := by
          apply hvp'.1
          intro hnil
          have h0 := hXV (X.getD 0 0)
            (by rw [list_getD_eq_getElem _ _ _ hd]; exact List.getElem_mem hd)
          rw [hnil] at h0; cases h0
        simp only [hd0, decide_false, Bool.false_eq_true, ↓reduceIte] at hb
        by_cases hB : B < X.length ^ X.length * 2 ^ X.length
        · simp only [hB, decide_true, ↓reduceIte] at hb; cases hb
        · have hBge : X.length ^ X.length * 2 ^ X.length ≤ B := Nat.le_of_not_lt hB
          have hmin : min B (X.length ^ X.length * 2 ^ X.length) =
              X.length ^ X.length * 2 ^ X.length := Nat.min_eq_right hBge
          simp only [hB, decide_false, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hb
          set V := x.graph.distinctVertices
          set I := V.filter fun w => !(X.any fun u => decide (u = w))
          set Iu := I.filter fun w => !(x.precolorAt w).isSome
          set Ip := I.filter fun w => (x.precolorAt w).isSome
          have hI_nodup : I.Nodup := x.graph.nodup_distinctVertices.filter _
          have hIu_nodup : Iu.Nodup := hI_nodup.filter _
          have hIp_nodup : Ip.Nodup := hI_nodup.filter _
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
          have hmemI_of_notX : ∀ v ∈ x.graph.vertices, v ∉ X → v ∈ I := fun v hv hvX => by
            rw [List.mem_filter]
            refine ⟨Graph.mem_distinctVertices.mpr hv, ?_⟩
            simp only [Bool.not_eq_true', List.any_eq_false, decide_eq_true_eq]
            intro u hu heq; exact hvX (heq ▸ hu)
          have hIp_pre : ∀ w ∈ Ip, (x.precolorAt w).isSome = true := fun w hw =>
            (List.mem_filter.mp hw).2
          have hb_iff : b = true ↔ ∃ code < X.length ^ X.length, ∃ mask < 2 ^ X.length,
              mhvCodeValid x X I code mask = true ∧
              x.target ≤ mhvCodeScore x X I Iu Ip code mask := by
            rw [← hb, List.any_eq_true]
            simp only [List.mem_range, hmin, Bool.and_eq_true, decide_eq_true_eq]
            have hpow2 : 0 < 2 ^ X.length := Nat.two_pow_pos _
            constructor
            · rintro ⟨idx, hidx, hval, hsc⟩
              exact ⟨idx / 2 ^ X.length, Nat.div_lt_of_lt_mul (by rwa [mul_comm]),
                idx % 2 ^ X.length, Nat.mod_lt _ hpow2, hval, hsc⟩
            · rintro ⟨code, hcode, mask, hmask, hval, hsc⟩
              refine ⟨code * 2 ^ X.length + mask, ?_, ?_, ?_⟩
              · have hmul : (code + 1) * 2 ^ X.length ≤ X.length ^ X.length * 2 ^ X.length :=
                  Nat.mul_le_mul_right _ hcode
                rw [Nat.succ_mul] at hmul; omega
              · have hdiv : (code * 2 ^ X.length + mask) / 2 ^ X.length = code := by
                  rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_left _ _ hpow2,
                    Nat.div_eq_of_lt hmask, zero_add]
                have hmod : (code * 2 ^ X.length + mask) % 2 ^ X.length = mask := by
                  rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hmask]
                rwa [hdiv, hmod]
              · have hdiv : (code * 2 ^ X.length + mask) / 2 ^ X.length = code := by
                  rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_left _ _ hpow2,
                    Nat.div_eq_of_lt hmask, zero_add]
                have hmod : (code * 2 ^ X.length + mask) % 2 ^ X.length = mask := by
                  rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hmask]
                rwa [hdiv, hmod]
          rw [hb_iff]
          constructor
          · -- Soundness: valid `(code, mask)` yields a coloring achieving `≥ mhvCodeScore`.
            rintro ⟨code, _, mask, _, hval, htarget⟩
            unfold mhvCodeValid at hval
            simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
              decide_eq_true_eq, List.all_eq_true, List.mem_range] at hval
            obtain ⟨⟨⟨⟨hlen_le, hX_int⟩, hY_disj⟩, hforc_ok⟩, hpair_ok⟩ := hval
            set parts := activeParts X.length code
            obtain ⟨φ, _, hφ_fix, hφ_sum⟩ := mhvIpScore_attain (x := x) (X := X) (I := I) (Ip := Ip)
              (code := code) (mask := mask) hℓpos hvp'.2 hXV hIV hIpV hIp_pre hlen_le
              (fun p₁ hp₁ p₂ hp₂ hne c₁ c₂ hc₁ hc₂ => by
                have h := hpair_ok p₁ hp₁ p₂ hp₂
                simp only [hne, false_or, hc₁, hc₂, decide_eq_true_eq] at h
                exact h)
            let fc : ℕ → Fin x.numColors := fun v =>
              if v ∈ X then φ (partOf X.length code (X.idxOf v))
              else
                match x.precolorAt v with
                | some col =>
                  if hlt : col < x.numColors then ⟨col, hlt⟩ else ⟨0, hℓpos⟩
                | none =>
                  let yHits := (List.range X.length).filter fun i =>
                    bitAt mask i && x.graph.adjBool v (X.getD i 0)
                  if !yHits.isEmpty then φ (partOf X.length code (yHits.headD 0))
                  else if !(nbrParts x.graph X code v).isEmpty then
                    φ ((nbrParts x.graph X code v).headD 0)
                  else ⟨0, hℓpos⟩
            let c : {v // v ∈ x.graph.vertices} → Fin x.numColors := fun v => fc v.1
            have hfc_X : ∀ i (hi : i < X.length),
                fc (X.getD i 0) = φ (partOf X.length code i) := by
              intro i hi
              have hmem : X.getD i 0 ∈ X := by
                rw [list_getD_eq_getElem _ _ _ hi]; exact List.getElem_mem hi
              have hidx : X.idxOf (X.getD i 0) = i := by
                rw [list_getD_eq_getElem _ _ _ hi]
                exact List.Nodup.idxOf_getElem hX_nodup i hi
              simp only [fc, hmem, ↓reduceIte, hidx]
            have hext : x.ExtendsPrecoloring c := by
              intro v col hpc
              change (fc v.1).1 = col
              by_cases hvX : v.1 ∈ X
              · obtain ⟨i, hi, hXi⟩ := List.mem_iff_getElem.mp hvX
                have hget : X.getD i 0 = v.1 := by rw [list_getD_eq_getElem _ _ _ hi, hXi]
                rw [← hget, hfc_X i hi]
                have hpmem : partOf X.length code i ∈ parts :=
                  (mem_activeParts_iff hd).mpr ⟨i, hi, rfl⟩
                have hcol_mem : col ∈ mhvPartPrecolors x X I code mask (partOf X.length code i) :=
                  mem_mhvPartPrecolors_iff.mpr (Or.inl ⟨i, hi, rfl, hget ▸ hpc⟩)
                have hforc : mhvForced x X I code mask (partOf X.length code i) = some col :=
                  hforc_ok _ hpmem col hcol_mem
                exact hφ_fix _ hpmem col hforc
              · have hlt : col < x.numColors := hvp'.2 v.1 v.2 col hpc
                simp only [fc, hvX, ↓reduceIte, hpc, hlt, ↓reduceDIte]
            refine ⟨c, hext, ?_⟩
            let setY : Finset {v // v ∈ x.graph.vertices} :=
              Finset.univ.filter fun v => ∃ i < X.length, bitAt mask i = true ∧ X.getD i 0 = v.1
            let setIu : Finset {v // v ∈ x.graph.vertices} :=
              Finset.univ.filter fun v => v.1 ∈ Iu ∧ (nbrParts x.graph X code v.1).length ≤ 1
            let setIpIso : Finset {v // v ∈ x.graph.vertices} :=
              Finset.univ.filter fun v => v.1 ∈ Ip ∧ (nbrParts x.graph X code v.1).isEmpty = true
            let setIpMatch : Finset {v // v ∈ x.graph.vertices} :=
              Finset.univ.filter fun v => v.1 ∈ Ip ∧
                (nbrParts x.graph X code v.1).length = 1 ∧
                x.precolorAt v.1 = some (φ ((nbrParts x.graph X code v.1).headD 0)).1
            have hY_hap : setY ⊆ happyVertices x.graph.induced c := by
              intro v hv
              obtain ⟨i, hi, hbi, hXi⟩ := (Finset.mem_filter.mp hv).2
              rw [mem_happyVertices]
              intro u hadj
              have hadjG : x.graph.toSimpleGraph.Adj v.1 u.1 := Graph.induced_adj.mp hadj
              have hcv : c v = φ (partOf X.length code i) := by
                change fc v.1 = _; rw [← hXi, hfc_X i hi]
              rw [hcv]
              change fc u.1 = φ (partOf X.length code i)
              by_cases huX : u.1 ∈ X
              · obtain ⟨j, hj, hXj⟩ := List.mem_iff_getElem.mp huX
                have hgetJ : X.getD j 0 = u.1 := by rw [list_getD_eq_getElem _ _ _ hj, hXj]
                rw [← hgetJ, hfc_X j hj]
                have hadjB : x.graph.adjBool (X.getD i 0) (X.getD j 0) = true :=
                  (x.graph.adjBool_eq_true_iff _ _).mpr (by rw [hXi, hgetJ]; exact hadjG)
                rcases hX_int i hi with hnot | hall
                · exact absurd hbi (by simp [hnot])
                · rcases hall j hj with hna | hpeq
                  · exact absurd hadjB (by rw [hna]; decide)
                  · exact congrArg φ hpeq
              · have huI : u.1 ∈ I := hmemI_of_notX u.1 u.2 huX
                have hadjB : x.graph.adjBool u.1 (X.getD i 0) = true :=
                  (x.graph.adjBool_eq_true_iff _ _).mpr (by rw [hXi]; exact hadjG.symm)
                cases hpc : x.precolorAt u.1 with
                | some col =>
                  have hlt : col < x.numColors := hvp'.2 u.1 u.2 col hpc
                  simp only [fc, huX, ↓reduceIte, hpc, hlt, ↓reduceDIte]
                  have hpmem : partOf X.length code i ∈ parts :=
                    (mem_activeParts_iff hd).mpr ⟨i, hi, rfl⟩
                  have hcol_mem :
                      col ∈ mhvPartPrecolors x X I code mask (partOf X.length code i) :=
                    mem_mhvPartPrecolors_iff.mpr (Or.inr ⟨u.1, huI, hpc, i, hi, hbi, rfl, hadjB⟩)
                  have hforc : mhvForced x X I code mask (partOf X.length code i) = some col :=
                    hforc_ok _ hpmem col hcol_mem
                  exact Fin.ext (hφ_fix _ hpmem col hforc).symm
                | none =>
                  set yHits := (List.range X.length).filter fun j =>
                    bitAt mask j && x.graph.adjBool u.1 (X.getD j 0)
                  have hi_hit : i ∈ yHits := by
                    rw [List.mem_filter, List.mem_range]
                    exact ⟨hi, by simp only [hbi, hadjB, Bool.and_self]⟩
                  have hne : yHits.isEmpty = false :=
                    List.isEmpty_eq_false_iff.mpr (List.ne_nil_of_mem hi_hit)
                  have hhead_mem : yHits.headD 0 ∈ yHits := by
                    cases hy : yHits with
                    | nil => simp [hy] at hne
                    | cons a t => simp
                  have hf := List.mem_filter.mp hhead_mem
                  have hj : yHits.headD 0 < X.length := List.mem_range.mp hf.1
                  have hbj : bitAt mask (yHits.headD 0) = true := (Bool.and_eq_true_iff.mp hf.2).1
                  have hadjJ : x.graph.adjBool u.1 (X.getD (yHits.headD 0) 0) = true :=
                    (Bool.and_eq_true_iff.mp hf.2).2
                  have hpeq : partOf X.length code (yHits.headD 0) = partOf X.length code i := by
                    rcases hY_disj u.1 huI (yHits.headD 0) hj i hi with hnot | hpeq
                    · exfalso
                      have ht : (bitAt mask (yHits.headD 0) && bitAt mask i &&
                          x.graph.adjBool u.1 (X.getD (yHits.headD 0) 0) &&
                          x.graph.adjBool u.1 (X.getD i 0)) = true := by
                        simp only [hbj, hbi, hadjJ, hadjB, Bool.and_self]
                      rw [ht] at hnot; cases hnot
                    · exact hpeq
                  simp only [fc, huX, ↓reduceIte, hpc]
                  change (if !yHits.isEmpty then
                    φ (partOf X.length code (yHits.headD 0)) else _) = _
                  simp only [hne, Bool.not_false, ↓reduceIte, hpeq]
            have hIu_hap : setIu ⊆ happyVertices x.graph.induced c := by
              intro v hv
              obtain ⟨hvIu, hlen1⟩ := (Finset.mem_filter.mp hv).2
              rw [mem_happyVertices]
              intro u hadj
              have hvX : v.1 ∉ X := fun h => hdisj_XIu v.1 h hvIu
              have hadjG : x.graph.toSimpleGraph.Adj v.1 u.1 := Graph.induced_adj.mp hadj
              have huX : u.1 ∈ X := (hcov v.1 v.2 u.1 u.2 hadjG).resolve_left hvX
              obtain ⟨i, hi, hXi⟩ := List.mem_iff_getElem.mp huX
              have hgetI : X.getD i 0 = u.1 := by rw [list_getD_eq_getElem _ _ _ hi, hXi]
              have hadjB : x.graph.adjBool v.1 (X.getD i 0) = true :=
                (x.graph.adjBool_eq_true_iff _ _).mpr (by rw [hgetI]; exact hadjG)
              have hpmem : partOf X.length code i ∈ nbrParts x.graph X code v.1 :=
                (mem_nbrParts_iff hd).mpr ⟨i, hi, rfl, hadjB⟩
              have hsingle : ∀ q ∈ nbrParts x.graph X code v.1, q = partOf X.length code i := by
                intro q hq
                cases hn : nbrParts x.graph X code v.1 with
                | nil => rw [hn] at hpmem; cases hpmem
                | cons a t =>
                  rw [hn] at hlen1 hpmem hq
                  simp only [List.length_cons] at hlen1
                  have ht : t = [] := List.eq_nil_of_length_eq_zero (by omega)
                  subst ht
                  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpmem hq
                  exact hq.trans hpmem.symm
              have hhead : (nbrParts x.graph X code v.1).headD 0 = partOf X.length code i := by
                cases hn : nbrParts x.graph X code v.1 with
                | nil => rw [hn] at hpmem; cases hpmem
                | cons a t =>
                  simp only [List.headD_cons]
                  exact hsingle a (hn ▸ List.mem_cons_self)
              have hne_nbr : (nbrParts x.graph X code v.1).isEmpty = false :=
                List.isEmpty_eq_false_iff.mpr (List.ne_nil_of_mem hpmem)
              have hpc : x.precolorAt v.1 = none := by
                have h := (List.mem_filter.mp hvIu).2
                cases hp : x.precolorAt v.1 with
                | none => rfl
                | some _ => simp [hp] at h
              change fc u.1 = fc v.1
              rw [← hgetI, hfc_X i hi]
              simp only [fc, hvX, ↓reduceIte, hpc]
              set yHits := (List.range X.length).filter fun j =>
                bitAt mask j && x.graph.adjBool v.1 (X.getD j 0)
              cases hy : yHits.isEmpty with
              | false =>
                simp only [Bool.not_false, ↓reduceIte]
                have hhm : yHits.headD 0 ∈ yHits := by
                  cases hl : yHits with
                  | nil => simp [hl] at hy
                  | cons a t => simp
                have hf := List.mem_filter.mp hhm
                have hj : yHits.headD 0 < X.length := List.mem_range.mp hf.1
                have hadjJ : x.graph.adjBool v.1 (X.getD (yHits.headD 0) 0) = true :=
                  (Bool.and_eq_true_iff.mp hf.2).2
                have hq := hsingle _ ((mem_nbrParts_iff hd).mpr ⟨_, hj, rfl, hadjJ⟩)
                rw [hq]
              | true =>
                simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, hne_nbr,
                  Bool.not_false, hhead]
            have hIpIso_hap : setIpIso ⊆ happyVertices x.graph.induced c := by
              intro v hv
              obtain ⟨hvIp, hemp⟩ := (Finset.mem_filter.mp hv).2
              rw [mem_happyVertices]
              intro u hadj
              have hvX : v.1 ∉ X := fun h => hdisj_XIp v.1 h hvIp
              have hadjG : x.graph.toSimpleGraph.Adj v.1 u.1 := Graph.induced_adj.mp hadj
              have huX : u.1 ∈ X := (hcov v.1 v.2 u.1 u.2 hadjG).resolve_left hvX
              obtain ⟨i, hi, hXi⟩ := List.mem_iff_getElem.mp huX
              have hgetI : X.getD i 0 = u.1 := by rw [list_getD_eq_getElem _ _ _ hi, hXi]
              have hpmem : partOf X.length code i ∈ nbrParts x.graph X code v.1 :=
                (mem_nbrParts_iff hd).mpr ⟨i, hi, rfl,
                  (x.graph.adjBool_eq_true_iff _ _).mpr (by rw [hgetI]; exact hadjG)⟩
              rw [List.isEmpty_iff.mp hemp] at hpmem; cases hpmem
            have hIpMatch_hap : setIpMatch ⊆ happyVertices x.graph.induced c := by
              intro v hv
              obtain ⟨hvIp, hlen1, hpc⟩ := (Finset.mem_filter.mp hv).2
              rw [mem_happyVertices]
              intro u hadj
              have hvX : v.1 ∉ X := fun h => hdisj_XIp v.1 h hvIp
              have hadjG : x.graph.toSimpleGraph.Adj v.1 u.1 := Graph.induced_adj.mp hadj
              have huX : u.1 ∈ X := (hcov v.1 v.2 u.1 u.2 hadjG).resolve_left hvX
              obtain ⟨i, hi, hXi⟩ := List.mem_iff_getElem.mp huX
              have hgetI : X.getD i 0 = u.1 := by rw [list_getD_eq_getElem _ _ _ hi, hXi]
              have hpmem : partOf X.length code i ∈ nbrParts x.graph X code v.1 :=
                (mem_nbrParts_iff hd).mpr ⟨i, hi, rfl,
                  (x.graph.adjBool_eq_true_iff _ _).mpr (by rw [hgetI]; exact hadjG)⟩
              have hhead : (nbrParts x.graph X code v.1).headD 0 = partOf X.length code i := by
                cases hn : nbrParts x.graph X code v.1 with
                | nil => rw [hn] at hpmem; cases hpmem
                | cons a t =>
                  rw [hn] at hlen1 hpmem
                  simp only [List.length_cons] at hlen1
                  have ht : t = [] := List.eq_nil_of_length_eq_zero (by omega)
                  subst ht
                  simp only [List.headD_cons]
                  exact (List.mem_singleton.mp hpmem).symm
              change fc u.1 = fc v.1
              rw [← hgetI, hfc_X i hi]
              simp only [fc, hvX, ↓reduceIte, hpc, hhead]
              split_ifs with hlt'
              · exact Fin.ext rfl
              · exact absurd (φ _).2 hlt'
            have hcardY :
                setY.card = ((List.range X.length).filter fun i => bitAt mask i).length := by
              rw [← List.toFinset_card_of_nodup (List.nodup_range.filter _)]
              symm
              refine Finset.card_bij
                (fun i hi =>
                  let hlt := List.mem_range.mp (List.mem_filter.mp (List.mem_toFinset.mp hi)).1
                  ⟨X.getD i 0, hXV _ (by
                    rw [list_getD_eq_getElem _ _ _ hlt]; exact List.getElem_mem hlt)⟩) ?_ ?_ ?_
              · intro i hi
                have hf := List.mem_filter.mp (List.mem_toFinset.mp hi)
                exact Finset.mem_filter.mpr
                  ⟨Finset.mem_univ _, i, List.mem_range.mp hf.1, hf.2, rfl⟩
              · intro i₁ h₁ i₂ h₂ heq
                have hlt1 := List.mem_range.mp (List.mem_filter.mp (List.mem_toFinset.mp h₁)).1
                have hlt2 := List.mem_range.mp (List.mem_filter.mp (List.mem_toFinset.mp h₂)).1
                have hv : X.getD i₁ 0 = X.getD i₂ 0 := congrArg Subtype.val heq
                rw [list_getD_eq_getElem _ _ _ hlt1, list_getD_eq_getElem _ _ _ hlt2] at hv
                exact (List.Nodup.getElem_inj_iff hX_nodup).mp hv
              · intro v hv
                obtain ⟨i, hi, hbi, hXi⟩ := (Finset.mem_filter.mp hv).2
                exact ⟨i, List.mem_toFinset.mpr (List.mem_filter.mpr ⟨List.mem_range.mpr hi, hbi⟩),
                  Subtype.ext hXi⟩
            have hcardIu : setIu.card =
                (Iu.filter fun w => decide ((nbrParts x.graph X code w).length ≤ 1)).length := by
              rw [← List.toFinset_card_of_nodup (hIu_nodup.filter _)]
              symm
              refine Finset.card_bij
                (fun w hw => ⟨w, hIuV w (List.mem_filter.mp (List.mem_toFinset.mp hw)).1⟩) ?_ ?_ ?_
              · intro w hw
                have hf := List.mem_filter.mp (List.mem_toFinset.mp hw)
                exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf.1, of_decide_eq_true hf.2⟩
              · intro _ _ _ _ heq; exact congrArg Subtype.val heq
              · intro v hv
                obtain ⟨hvIu, hl⟩ := (Finset.mem_filter.mp hv).2
                exact ⟨v.1, List.mem_toFinset.mpr (List.mem_filter.mpr ⟨hvIu, decide_eq_true hl⟩),
                  Subtype.ext rfl⟩
            have hcardIpIso : setIpIso.card =
                (Ip.filter fun w => (nbrParts x.graph X code w).isEmpty).length := by
              rw [← List.toFinset_card_of_nodup (hIp_nodup.filter _)]
              symm
              refine Finset.card_bij
                (fun w hw => ⟨w, hIpV w (List.mem_filter.mp (List.mem_toFinset.mp hw)).1⟩) ?_ ?_ ?_
              · intro w hw
                have hf := List.mem_filter.mp (List.mem_toFinset.mp hw)
                exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf.1, hf.2⟩
              · intro _ _ _ _ heq; exact congrArg Subtype.val heq
              · intro v hv
                obtain ⟨hvIp, he⟩ := (Finset.mem_filter.mp hv).2
                exact ⟨v.1, List.mem_toFinset.mpr (List.mem_filter.mpr ⟨hvIp, he⟩), Subtype.ext rfl⟩
            have hcardIpMatch : setIpMatch.card = mhvIpScore x X I Ip code mask := by
              rw [← hφ_sum]
              have hpart_bij : ∀ p ∈ parts.toFinset,
                  mhvWeight x X Ip code p (φ p).1 =
                    (setIpMatch.filter fun v =>
                      (nbrParts x.graph X code v.1).headD 0 = p).card := by
                intro p _
                rw [mhvWeight_eq_card_filter hIp_nodup hIpV]
                congr 1
                ext v
                simp only [setIpMatch, Finset.mem_filter, Finset.mem_univ, true_and]
                constructor
                · rintro ⟨hvIp, hpc, hlen1, hhead⟩
                  exact ⟨⟨hvIp, hlen1, by rw [hhead]; exact hpc⟩, hhead⟩
                · rintro ⟨⟨hvIp, hlen1, hpc⟩, hhead⟩
                  exact ⟨hvIp, hhead ▸ hpc, hlen1, hhead⟩
              rw [Finset.sum_congr rfl hpart_bij, ← Finset.card_biUnion]
              · congr 1
                ext v
                simp only [Finset.mem_biUnion, Finset.mem_filter]
                constructor
                · intro hv
                  have hf := (Finset.mem_filter.mp hv).2
                  have hhead_mem : (nbrParts x.graph X code v.1).headD 0 ∈ parts := by
                    cases hn : nbrParts x.graph X code v.1 with
                    | nil => rw [hn] at hf; simp at hf
                    | cons a t =>
                      exact mem_activeParts_of_mem_nbrParts (hn ▸ List.mem_cons_self)
                  exact ⟨_, List.mem_toFinset.mpr hhead_mem, hv, rfl⟩
                · rintro ⟨_, _, hv, _⟩; exact hv
              · intro p₁ _ p₂ _ hne
                change Disjoint _ _
                rw [Finset.disjoint_left]
                intro v h1 h2
                exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
            have hsub : setY ∪ setIu ∪ setIpIso ∪ setIpMatch ⊆ happyVertices x.graph.induced c :=
              Finset.union_subset (Finset.union_subset (Finset.union_subset hY_hap hIu_hap)
                hIpIso_hap) hIpMatch_hap
            have hd1 : Disjoint setY setIu := by
              rw [Finset.disjoint_left]
              intro v h1 h2
              obtain ⟨i, hi, _, hXi⟩ := (Finset.mem_filter.mp h1).2
              have hvX : v.1 ∈ X := by
                rw [← hXi, list_getD_eq_getElem _ _ _ hi]; exact List.getElem_mem hi
              exact hdisj_XIu v.1 hvX (Finset.mem_filter.mp h2).2.1
            have hd2 : Disjoint (setY ∪ setIu) setIpIso := by
              rw [Finset.disjoint_left]
              intro v h1 h2
              have hvIp := (Finset.mem_filter.mp h2).2.1
              rcases Finset.mem_union.mp h1 with h1a | h1b
              · obtain ⟨i, hi, _, hXi⟩ := (Finset.mem_filter.mp h1a).2
                have hvX : v.1 ∈ X := by
                  rw [← hXi, list_getD_eq_getElem _ _ _ hi]; exact List.getElem_mem hi
                exact hdisj_XIp v.1 hvX hvIp
              · exact hdisj_IuIp v.1 (Finset.mem_filter.mp h1b).2.1 hvIp
            have hd3 : Disjoint (setY ∪ setIu ∪ setIpIso) setIpMatch := by
              rw [Finset.disjoint_left]
              intro v h1 h2
              obtain ⟨hvIp, hlen1, _⟩ := (Finset.mem_filter.mp h2).2
              rcases Finset.mem_union.mp h1 with h1ab | h1c
              · rcases Finset.mem_union.mp h1ab with h1a | h1b
                · obtain ⟨i, hi, _, hXi⟩ := (Finset.mem_filter.mp h1a).2
                  have hvX : v.1 ∈ X := by
                    rw [← hXi, list_getD_eq_getElem _ _ _ hi]; exact List.getElem_mem hi
                  exact hdisj_XIp v.1 hvX hvIp
                · exact hdisj_IuIp v.1 (Finset.mem_filter.mp h1b).2.1 hvIp
              · have hemp := (Finset.mem_filter.mp h1c).2.2
                rw [List.isEmpty_iff.mp hemp] at hlen1; simp at hlen1
            have hle := Finset.card_le_card hsub
            rw [card_happyVertices, Finset.card_union_of_disjoint hd3,
              Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1,
              hcardY, hcardIu, hcardIpIso, hcardIpMatch] at hle
            unfold mhvCodeScore at htarget
            dsimp only at htarget
            omega
          · -- Completeness: any coloring induces valid `(code, mask)` with `score ≥ happyCount`.
            rintro ⟨c, hext, hcnt⟩
            let fc : ℕ → Fin x.numColors := fun v =>
              if hv : v ∈ x.graph.vertices then c ⟨v, hv⟩ else ⟨0, hℓpos⟩
            obtain ⟨code, hcode_lt, hcode_eq⟩ := exists_code_for_coloring hd fc
            obtain ⟨mask, hmask_lt, hmask_iff⟩ := exists_mask_for_pred X.length fun i =>
              ∃ hi : i < X.length,
                IsHappyVertex x.graph.induced c
                  ⟨X.getD i 0, hXV _ (by
                    rw [list_getD_eq_getElem _ _ _ hi]; exact List.getElem_mem hi)⟩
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
            obtain ⟨_, φ, hφ_at, hφ_inj, _⟩ := mheCodeValid_of_coloring hd hXV c hext hcode_c
            set parts := activeParts X.length code
            have hpre_eq : ∀ p ∈ parts, ∀ col ∈ mhvPartPrecolors x X I code mask p,
                col = (φ p).1 := by
              intro p _ col hcol
              rcases mem_mhvPartPrecolors_iff.mp hcol with
                ⟨i, hi, rfl, hpc⟩ | ⟨w, hwI, hpc, i, hi, hbi, rfl, hadjB⟩
              · rw [hφ_at i hi]
                exact (hext _ col hpc).symm
              · obtain ⟨_, hYhap⟩ := (hmask_iff i hi).mp hbi
                have hadjG : x.graph.toSimpleGraph.Adj (X.getD i 0) w :=
                  ((x.graph.adjBool_eq_true_iff _ _).mp hadjB).symm
                have hce := hYhap ⟨w, hIV w hwI⟩ (Graph.induced_adj.mpr hadjG)
                rw [hφ_at i hi, ← hce]
                exact (hext ⟨w, hIV w hwI⟩ col hpc).symm
            have hφ_fix : ∀ p ∈ parts, ∀ col, mhvForced x X I code mask p = some col →
                (φ p).1 = col := fun p hp col hforc =>
              (hpre_eq p hp col (mhvForced_of_mem hforc)).symm
            have hlen_parts : parts.length ≤ x.numColors := by
              have hcard : parts.toFinset.card ≤ Fintype.card (Fin x.numColors) := by
                have hinj : Set.InjOn φ (parts.toFinset : Set ℕ) := fun p₁ hp₁ p₂ hp₂ heq =>
                  hφ_inj p₁ (List.mem_toFinset.mp hp₁) p₂ (List.mem_toFinset.mp hp₂) heq
                calc parts.toFinset.card
                    = (parts.toFinset.image φ).card := (Finset.card_image_of_injOn hinj).symm
                  _ ≤ Finset.univ.card := Finset.card_le_univ _
                  _ = Fintype.card (Fin x.numColors) := rfl
              rwa [List.toFinset_card_of_nodup (nodup_activeParts _ _), Fintype.card_fin] at hcard
            have hval_ok : mhvCodeValid x X I code mask = true := by
              unfold mhvCodeValid
              simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
                decide_eq_true_eq, List.all_eq_true, List.mem_range]
              refine ⟨⟨⟨⟨hlen_parts, fun i hi => ?_⟩, fun w hwI i hi j hj => ?_⟩,
                fun p hp col hcol => ?_⟩, fun p₁ hp₁ p₂ hp₂ => ?_⟩
              · by_cases hbi : bitAt mask i = true
                · right
                  intro j hj
                  by_cases hadj : x.graph.adjBool (X.getD i 0) (X.getD j 0) = true
                  · right
                    obtain ⟨_, hYhap⟩ := (hmask_iff i hi).mp hbi
                    have hjX := hXV (X.getD j 0)
                      (by rw [list_getD_eq_getElem _ _ _ hj]; exact List.getElem_mem hj)
                    have hce := hYhap ⟨X.getD j 0, hjX⟩
                      (Graph.induced_adj.mpr ((x.graph.adjBool_eq_true_iff _ _).mp hadj))
                    exact (hcode_c j hj i hi).mpr hce
                  · left; exact Bool.eq_false_iff.mpr hadj
                · left; exact Bool.eq_false_iff.mpr hbi
              · by_cases hall : (bitAt mask i && bitAt mask j &&
                    x.graph.adjBool w (X.getD i 0) && x.graph.adjBool w (X.getD j 0)) = true
                · right
                  simp only [Bool.and_eq_true] at hall
                  obtain ⟨_, hYi⟩ := (hmask_iff i hi).mp hall.1.1.1
                  obtain ⟨_, hYj⟩ := (hmask_iff j hj).mp hall.1.1.2
                  have hci := hYi ⟨w, hIV w hwI⟩
                    (Graph.induced_adj.mpr ((x.graph.adjBool_eq_true_iff _ _).mp hall.1.2).symm)
                  have hcj := hYj ⟨w, hIV w hwI⟩
                    (Graph.induced_adj.mpr ((x.graph.adjBool_eq_true_iff _ _).mp hall.2).symm)
                  exact (hcode_c i hi j hj).mpr (hci.symm.trans hcj)
                · left; exact Bool.eq_false_iff.mpr hall
              · have hsome : (mhvForced x X I code mask p).isSome = true :=
                  mhvForced_isSome_iff.mpr ⟨col, hcol⟩
                obtain ⟨c₀, hc₀⟩ := Option.isSome_iff_exists.mp hsome
                rw [hc₀]
                exact congrArg some ((hφ_fix p hp c₀ hc₀).symm.trans (hpre_eq p hp col hcol).symm)
              · by_cases heqp : p₁ = p₂
                · exact Or.inl heqp
                · right
                  cases hf1 : mhvForced x X I code mask p₁ with
                  | none => rfl
                  | some c₁ =>
                    cases hf2 : mhvForced x X I code mask p₂ with
                    | none => rfl
                    | some c₂ =>
                      simp only [decide_eq_true_eq]
                      intro hceq
                      have h1 := hφ_fix p₁ hp₁ c₁ hf1
                      have h2 := hφ_fix p₂ hp₂ c₂ hf2
                      exact heqp (hφ_inj p₁ hp₁ p₂ hp₂ (Fin.ext (by omega)))
            refine ⟨code, hcode_lt, mask, hmask_lt, hval_ok, ?_⟩
            let H := happyVertices x.graph.induced c
            let HX := H.filter fun v => v.1 ∈ X
            let HIu := H.filter fun v => v.1 ∈ Iu
            let HIpIso := H.filter fun v => v.1 ∈ Ip ∧ (nbrParts x.graph X code v.1).isEmpty = true
            let HIpNonIso :=
              H.filter fun v => v.1 ∈ Ip ∧ (nbrParts x.graph X code v.1).isEmpty = false
            have hH_sub : H ⊆ HX ∪ HIu ∪ HIpIso ∪ HIpNonIso := by
              intro v hv
              simp only [Finset.mem_union]
              by_cases hvX : v.1 ∈ X
              · exact Or.inl (Or.inl (Or.inl (Finset.mem_filter.mpr ⟨hv, hvX⟩)))
              · have hvI := hmemI_of_notX v.1 v.2 hvX
                cases hpc : (x.precolorAt v.1).isSome with
                | false =>
                  exact Or.inl (Or.inl (Or.inr
                    (Finset.mem_filter.mpr ⟨hv, List.mem_filter.mpr ⟨hvI, by simp [hpc]⟩⟩)))
                | true =>
                  have hvIp : v.1 ∈ Ip := List.mem_filter.mpr ⟨hvI, hpc⟩
                  cases hemp : (nbrParts x.graph X code v.1).isEmpty with
                  | true => exact Or.inl (Or.inr (Finset.mem_filter.mpr ⟨hv, hvIp, hemp⟩))
                  | false => exact Or.inr (Finset.mem_filter.mpr ⟨hv, hvIp, hemp⟩)
            have hHX_le :
                HX.card ≤ ((List.range X.length).filter fun i => bitAt mask i).length := by
              rw [← List.toFinset_card_of_nodup (List.nodup_range.filter _)]
              refine Finset.card_le_card_of_injOn (fun v => X.idxOf v.1) ?_ ?_
              · intro v hv
                have hf := Finset.mem_filter.mp hv
                have hi : X.idxOf v.1 < X.length := List.idxOf_lt_length_of_mem hf.2
                have hget : X.getD (X.idxOf v.1) 0 = v.1 := by
                  rw [list_getD_eq_getElem _ _ _ hi, List.getElem_idxOf hi]
                have hbi : bitAt mask (X.idxOf v.1) = true := (hmask_iff _ hi).mpr
                  ⟨hi, by
                    have hv' : (⟨X.getD (X.idxOf v.1) 0, hXV _ (by
                      rw [list_getD_eq_getElem _ _ _ hi]; exact List.getElem_mem hi)⟩ :
                      {v // v ∈ x.graph.vertices}) = v := Subtype.ext hget
                    rw [hv']; exact mem_happyVertices.mp hf.1⟩
                exact Finset.mem_coe.mpr (List.mem_toFinset.mpr
                  (List.mem_filter.mpr ⟨List.mem_range.mpr hi, hbi⟩))
              · intro v₁ h₁ v₂ h₂ heq
                have hv1 := (Finset.mem_filter.mp h₁).2
                have hv2 := (Finset.mem_filter.mp h₂).2
                have hi1 := List.idxOf_lt_length_of_mem hv1
                have hi2 := List.idxOf_lt_length_of_mem hv2
                have h1' : X[X.idxOf v₁.1]'hi1 = v₁.1 := List.getElem_idxOf hi1
                have h2' : X[X.idxOf v₂.1]'hi2 = v₂.1 := List.getElem_idxOf hi2
                exact Subtype.ext (by rw [← h1', ← h2']; simp only [heq])
            have hnbr_le1 : ∀ v ∈ H, (nbrParts x.graph X code v.1).length ≤ 1 := by
              intro v hv
              have hv_hap := mem_happyVertices.mp hv
              have hnod : (nbrParts x.graph X code v.1).Nodup := nodup_nbrParts _ _ _ _
              cases hn : nbrParts x.graph X code v.1 with
              | nil => simp
              | cons p₁ t =>
                cases ht : t with
                | nil => simp
                | cons p₂ rest =>
                  exfalso
                  rw [hn, ht, List.nodup_cons] at hnod
                  have hne : p₁ ≠ p₂ := fun h => hnod.1 (h ▸ List.mem_cons_self)
                  have hp1 : p₁ ∈ nbrParts x.graph X code v.1 := hn ▸ List.mem_cons_self
                  have hp2 : p₂ ∈ nbrParts x.graph X code v.1 :=
                    hn ▸ List.mem_cons_of_mem _ (ht ▸ List.mem_cons_self)
                  obtain ⟨i₁, hi₁, hpi1, hadj1⟩ := (mem_nbrParts_iff hd).mp hp1
                  obtain ⟨i₂, hi₂, hpi2, hadj2⟩ := (mem_nbrParts_iff hd).mp hp2
                  have h1X := hXV (X.getD i₁ 0)
                    (by rw [list_getD_eq_getElem _ _ _ hi₁]; exact List.getElem_mem hi₁)
                  have h2X := hXV (X.getD i₂ 0)
                    (by rw [list_getD_eq_getElem _ _ _ hi₂]; exact List.getElem_mem hi₂)
                  have hc1 := hv_hap ⟨X.getD i₁ 0, h1X⟩
                    (Graph.induced_adj.mpr ((x.graph.adjBool_eq_true_iff _ _).mp hadj1))
                  have hc2 := hv_hap ⟨X.getD i₂ 0, h2X⟩
                    (Graph.induced_adj.mpr ((x.graph.adjBool_eq_true_iff _ _).mp hadj2))
                  have hpeq := (hcode_c i₁ hi₁ i₂ hi₂).mpr (hc1.trans hc2.symm)
                  exact hne (hpi1.symm.trans (hpeq.trans hpi2))
            have hHIu_le : HIu.card ≤
                (Iu.filter fun w => decide ((nbrParts x.graph X code w).length ≤ 1)).length := by
              rw [← List.toFinset_card_of_nodup (hIu_nodup.filter _)]
              refine Finset.card_le_card_of_injOn Subtype.val ?_ (fun _ _ _ _ h => Subtype.ext h)
              intro v hv
              have hf := Finset.mem_filter.mp hv
              exact Finset.mem_coe.mpr (List.mem_toFinset.mpr
                (List.mem_filter.mpr ⟨hf.2, decide_eq_true (hnbr_le1 v hf.1)⟩))
            have hHIpIso_le : HIpIso.card ≤
                (Ip.filter fun w => (nbrParts x.graph X code w).isEmpty).length := by
              rw [← List.toFinset_card_of_nodup (hIp_nodup.filter _)]
              refine Finset.card_le_card_of_injOn Subtype.val ?_ (fun _ _ _ _ h => Subtype.ext h)
              intro v hv
              have hf := Finset.mem_filter.mp hv
              exact Finset.mem_coe.mpr
                (List.mem_toFinset.mpr (List.mem_filter.mpr ⟨hf.2.1, hf.2.2⟩))
            have hHIpNonIso_le : HIpNonIso.card ≤ mhvIpScore x X I Ip code mask := by
              have hle_sum : HIpNonIso.card ≤
                  ∑ p ∈ parts.toFinset, mhvWeight x X Ip code p (φ p).1 := by
                have hpart_le : ∀ p ∈ parts.toFinset,
                    (HIpNonIso.filter fun v => (nbrParts x.graph X code v.1).headD 0 = p).card ≤
                      mhvWeight x X Ip code p (φ p).1 := by
                  intro p _
                  rw [mhvWeight_eq_card_filter hIp_nodup hIpV]
                  refine Finset.card_le_card fun v hv => ?_
                  have hf1 := Finset.mem_filter.mp hv
                  have hf2 := Finset.mem_filter.mp hf1.1
                  have hlen1 : (nbrParts x.graph X code v.1).length = 1 := by
                    have hle1 := hnbr_le1 v hf2.1
                    have hpos1 : 0 < (nbrParts x.graph X code v.1).length :=
                      List.length_pos_of_ne_nil (List.isEmpty_eq_false_iff.mp hf2.2.2)
                    omega
                  have hp_mem : p ∈ nbrParts x.graph X code v.1 := by
                    rw [← hf1.2]
                    cases hn : nbrParts x.graph X code v.1 with
                    | nil => simp [hn] at hlen1
                    | cons a t => simp
                  obtain ⟨i, hi, hpi, hadj⟩ := (mem_nbrParts_iff hd).mp hp_mem
                  have hiX := hXV (X.getD i 0)
                    (by rw [list_getD_eq_getElem _ _ _ hi]; exact List.getElem_mem hi)
                  have hce := (mem_happyVertices.mp hf2.1) ⟨X.getD i 0, hiX⟩
                    (Graph.induced_adj.mpr ((x.graph.adjBool_eq_true_iff _ _).mp hadj))
                  obtain ⟨col, hpc⟩ := Option.isSome_iff_exists.mp (hIp_pre v.1 hf2.2.1)
                  have hcol_eq : col = (φ p).1 := by
                    rw [← hext v col hpc, ← hce, ← hφ_at i hi, hpi]
                  exact Finset.mem_filter.mpr
                    ⟨Finset.mem_univ _, hf2.2.1, hcol_eq ▸ hpc, hlen1, hf1.2⟩
                have hcover : HIpNonIso ⊆ parts.toFinset.biUnion fun p =>
                    HIpNonIso.filter fun v => (nbrParts x.graph X code v.1).headD 0 = p := by
                  intro v hv
                  have hf := Finset.mem_filter.mp hv
                  have hhead_mem : (nbrParts x.graph X code v.1).headD 0 ∈ parts := by
                    cases hn : nbrParts x.graph X code v.1 with
                    | nil => simp [hn] at hf
                    | cons a t =>
                      exact mem_activeParts_of_mem_nbrParts (hn ▸ List.mem_cons_self)
                  exact Finset.mem_biUnion.mpr ⟨_, List.mem_toFinset.mpr hhead_mem,
                    Finset.mem_filter.mpr ⟨hv, rfl⟩⟩
                exact (Finset.card_le_card hcover).trans
                  ((Finset.card_biUnion_le).trans (Finset.sum_le_sum hpart_le))
              exact hle_sum.trans
                (mhvIpScore_upper hvp'.2 hXV hIV hIpV hIp_pre φ hφ_inj hφ_fix)
            have hcard_le : happyVertexCount x.graph.induced c ≤
                HX.card + HIu.card + HIpIso.card + HIpNonIso.card := by
              rw [← card_happyVertices]
              calc H.card ≤ (HX ∪ HIu ∪ HIpIso ∪ HIpNonIso).card := Finset.card_le_card hH_sub
                _ ≤ (HX ∪ HIu ∪ HIpIso).card + HIpNonIso.card := Finset.card_union_le _ _
                _ ≤ (HX ∪ HIu).card + HIpIso.card + HIpNonIso.card := by
                  have := Finset.card_union_le (HX ∪ HIu) HIpIso; omega
                _ ≤ HX.card + HIu.card + HIpIso.card + HIpNonIso.card := by
                  have := Finset.card_union_le HX HIu; omega
            unfold mhvCodeScore
            dsimp only
            omega

private theorem tryMHVVC_complete (x : HappyColoringInstance) :
    ∃ B ≤ max (2 ^ x.graph.vertexCoverNum)
      (x.graph.vertexCoverNum ^ x.graph.vertexCoverNum * 2 ^ x.graph.vertexCoverNum),
      (tryMHVVC (x, B)).isSome = true := by
  set τ := x.graph.vertexCoverNum
  set B := max (2 ^ τ) (τ ^ τ * 2 ^ τ)
  refine ⟨B, le_rfl, ?_⟩
  unfold tryMHVVC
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
    · have hpow1 : X.length ^ X.length ≤ τ ^ τ := by
        calc X.length ^ X.length ≤ τ ^ X.length := Nat.pow_le_pow_left hXlen _
          _ ≤ τ ^ τ := Nat.pow_le_pow_right (by omega) hXlen
      have hpow2 : 2 ^ X.length ≤ 2 ^ τ := Nat.pow_le_pow_right (by norm_num) hXlen
      have hprod : X.length ^ X.length * 2 ^ X.length ≤ τ ^ τ * 2 ^ τ :=
        Nat.mul_le_mul hpow1 hpow2
      have hnotlt : ¬ B < X.length ^ X.length * 2 ^ X.length := by
        have : τ ^ τ * 2 ^ τ ≤ B := le_max_right _ _
        omega
      simp [hd0, hnotlt]

/-! ### 3. Polynomial-time computability of `tryMHVVC` -/

private theorem computableInPolyTime_mhvCodeValid :
    ComputableInPolyTime
      (fun q : ((HappyColoringInstance × List ℕ) × List ℕ) × (ℕ × ℕ) =>
        mhvCodeValid q.1.1.1 q.1.1.2 q.1.2 q.2.1 q.2.2)
      (encPair (encPair (encPair encHappyColoringInstance (encList encNat)) (encList encNat))
        (encPair encNat encNat)) encBool := by
  unfold mhvCodeValid
  let encQ := encPair (encPair (encPair encHappyColoringInstance (encList encNat))
    (encList encNat)) (encPair encNat encNat)
  have hx : ComputableInPolyTime
      (fun q : ((HappyColoringInstance × List ℕ) × List ℕ) × (ℕ × ℕ) => q.1.1.1)
      encQ encHappyColoringInstance :=
    (ComputableInPolyTime.fst _ _).comp
      ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _))
  have hX : ComputableInPolyTime
      (fun q : ((HappyColoringInstance × List ℕ) × List ℕ) × (ℕ × ℕ) => q.1.1.2)
      encQ (encList encNat) :=
    (ComputableInPolyTime.snd _ _).comp
      ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _))
  have hI : ComputableInPolyTime
      (fun q : ((HappyColoringInstance × List ℕ) × List ℕ) × (ℕ × ℕ) => q.1.2)
      encQ (encList encNat) :=
    (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)
  have hcode : ComputableInPolyTime
      (fun q : ((HappyColoringInstance × List ℕ) × List ℕ) × (ℕ × ℕ) => q.2.1) encQ encNat :=
    (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.snd _ _)
  have hmask : ComputableInPolyTime
      (fun q : ((HappyColoringInstance × List ℕ) × List ℕ) × (ℕ × ℕ) => q.2.2) encQ encNat :=
    (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.snd _ _)
  have hdU := (ComputableInPolyTime.length_list encNat).comp hX
  have hrng := ComputableInPolyTime.range.comp hdU
  have hparts := computableInPolyTime_activeParts.comp (hdU.prod hcode)
  have hc1 := ComputableInPolyTime.binary_le.comp
    ((ComputableInPolyTime.unary_to_binary.comp
      ((ComputableInPolyTime.length_list encUnary).comp hparts)).prod
      (computableInPolyTime_numColors.comp hx))
  have hc2 : ComputableInPolyTime
      (fun q : ((HappyColoringInstance × List ℕ) × List ℕ) × (ℕ × ℕ) =>
        (List.range q.1.1.2.length).all fun i =>
          !bitAt q.2.2 i ||
          (List.range q.1.1.2.length).all fun j =>
            !q.1.1.1.graph.adjBool (q.1.1.2.getD i 0) (q.1.1.2.getD j 0) ||
            decide (partOf q.1.1.2.length q.2.1 j = partOf q.1.1.2.length q.2.1 i))
      encQ encBool := by
    refine ComputableInPolyTime.allWithInput hrng ?_
    have hbit := computableInPolyTime_bitAt.comp
      ((hmask.comp (ComputableInPolyTime.fst _ _)).prod (ComputableInPolyTime.snd _ _))
    refine ComputableInPolyTime.bool_or' (ComputableInPolyTime.bool_not.comp hbit)
      (ComputableInPolyTime.allWithInput (hrng.comp (ComputableInPolyTime.fst _ _)) ?_)
    let encS := encPair (encPair encQ encUnary) encUnary
    have hq : ComputableInPolyTime
        (fun s : ((((HappyColoringInstance × List ℕ) × List ℕ) × (ℕ × ℕ)) × ℕ) × ℕ => s.1.1)
        encS encQ := (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)
    have hiU : ComputableInPolyTime
        (fun s : ((((HappyColoringInstance × List ℕ) × List ℕ) × (ℕ × ℕ)) × ℕ) × ℕ => s.1.2)
        encS encUnary := (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)
    have hjU : ComputableInPolyTime
        (fun s : ((((HappyColoringInstance × List ℕ) × List ℕ) × (ℕ × ℕ)) × ℕ) × ℕ => s.2)
        encS encUnary := ComputableInPolyTime.snd _ _
    have hXi := ComputableInPolyTime.listGetD_binary (encA := encNat) 0 (hX.comp hq)
      (ComputableInPolyTime.unary_to_binary.comp hiU)
    have hXj := ComputableInPolyTime.listGetD_binary (encA := encNat) 0 (hX.comp hq)
      (ComputableInPolyTime.unary_to_binary.comp hjU)
    have hadj := Graph.computableInPolyTime_adjBool_comp
      (computableInPolyTime_graph.comp (hx.comp hq)) hXi hXj
    have hpi := computableInPolyTime_partOf.comp (((hdU.comp hq).prod (hcode.comp hq)).prod hiU)
    have hpj := computableInPolyTime_partOf.comp (((hdU.comp hq).prod (hcode.comp hq)).prod hjU)
    exact ComputableInPolyTime.bool_or' (ComputableInPolyTime.bool_not.comp hadj)
      (ComputableInPolyTime.decide_eq' hpj hpi)
  have hc3 : ComputableInPolyTime
      (fun q : ((HappyColoringInstance × List ℕ) × List ℕ) × (ℕ × ℕ) =>
        q.1.2.all fun w =>
          (List.range q.1.1.2.length).all fun i =>
            (List.range q.1.1.2.length).all fun j =>
              !(bitAt q.2.2 i && bitAt q.2.2 j &&
                q.1.1.1.graph.adjBool w (q.1.1.2.getD i 0) &&
                q.1.1.1.graph.adjBool w (q.1.1.2.getD j 0)) ||
              decide (partOf q.1.1.2.length q.2.1 i = partOf q.1.1.2.length q.2.1 j))
      encQ encBool := by
    refine ComputableInPolyTime.allWithInput hI ?_
    refine ComputableInPolyTime.allWithInput (hrng.comp (ComputableInPolyTime.fst _ _)) ?_
    refine ComputableInPolyTime.allWithInput
      (hrng.comp ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _))) ?_
    let encT := encPair (encPair (encPair encQ encNat) encUnary) encUnary
    have hq : ComputableInPolyTime
        (fun t : (((((HappyColoringInstance × List ℕ) × List ℕ) × (ℕ × ℕ)) × ℕ) × ℕ) × ℕ =>
          t.1.1.1) encT encQ :=
      (ComputableInPolyTime.fst _ _).comp
        ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _))
    have hw : ComputableInPolyTime
        (fun t : (((((HappyColoringInstance × List ℕ) × List ℕ) × (ℕ × ℕ)) × ℕ) × ℕ) × ℕ =>
          t.1.1.2) encT encNat :=
      (ComputableInPolyTime.snd _ _).comp
        ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _))
    have hiU : ComputableInPolyTime
        (fun t : (((((HappyColoringInstance × List ℕ) × List ℕ) × (ℕ × ℕ)) × ℕ) × ℕ) × ℕ =>
          t.1.2) encT encUnary :=
      (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)
    have hjU : ComputableInPolyTime
        (fun t : (((((HappyColoringInstance × List ℕ) × List ℕ) × (ℕ × ℕ)) × ℕ) × ℕ) × ℕ =>
          t.2) encT encUnary := ComputableInPolyTime.snd _ _
    have hbi := computableInPolyTime_bitAt.comp ((hmask.comp hq).prod hiU)
    have hbj := computableInPolyTime_bitAt.comp ((hmask.comp hq).prod hjU)
    have hXi := ComputableInPolyTime.listGetD_binary (encA := encNat) 0 (hX.comp hq)
      (ComputableInPolyTime.unary_to_binary.comp hiU)
    have hXj := ComputableInPolyTime.listGetD_binary (encA := encNat) 0 (hX.comp hq)
      (ComputableInPolyTime.unary_to_binary.comp hjU)
    have hG := computableInPolyTime_graph.comp (hx.comp hq)
    have hadji := Graph.computableInPolyTime_adjBool_comp hG hw hXi
    have hadjj := Graph.computableInPolyTime_adjBool_comp hG hw hXj
    have hpi := computableInPolyTime_partOf.comp (((hdU.comp hq).prod (hcode.comp hq)).prod hiU)
    have hpj := computableInPolyTime_partOf.comp (((hdU.comp hq).prod (hcode.comp hq)).prod hjU)
    exact ComputableInPolyTime.bool_or'
      (ComputableInPolyTime.bool_not.comp
        (ComputableInPolyTime.bool_and'
          (ComputableInPolyTime.bool_and' (ComputableInPolyTime.bool_and' hbi hbj) hadji) hadjj))
      (ComputableInPolyTime.decide_eq' hpi hpj)
  have hc4 : ComputableInPolyTime
      (fun q : ((HappyColoringInstance × List ℕ) × List ℕ) × (ℕ × ℕ) =>
        (activeParts q.1.1.2.length q.2.1).all fun p =>
          (mhvPartPrecolors q.1.1.1 q.1.1.2 q.1.2 q.2.1 q.2.2 p).all fun col =>
            decide (mhvForced q.1.1.1 q.1.1.2 q.1.2 q.2.1 q.2.2 p = some col))
      encQ encBool := by
    refine ComputableInPolyTime.allWithInput hparts ?_
    refine ComputableInPolyTime.allWithInput computableInPolyTime_mhvPartPrecolors ?_
    exact ComputableInPolyTime.decide_eq'
      (computableInPolyTime_mhvForced.comp (ComputableInPolyTime.fst _ _))
      ((ComputableInPolyTime.optionSome _).comp (ComputableInPolyTime.snd _ _))
  have hc5 : ComputableInPolyTime
      (fun q : ((HappyColoringInstance × List ℕ) × List ℕ) × (ℕ × ℕ) =>
        (activeParts q.1.1.2.length q.2.1).all fun p₁ =>
          (activeParts q.1.1.2.length q.2.1).all fun p₂ =>
            decide (p₁ = p₂) ||
            match mhvForced q.1.1.1 q.1.1.2 q.1.2 q.2.1 q.2.2 p₁,
                mhvForced q.1.1.1 q.1.1.2 q.1.2 q.2.1 q.2.2 p₂ with
            | some c₁, some c₂ => decide (c₁ ≠ c₂)
            | _, _ => true) encQ encBool := by
    refine ComputableInPolyTime.allWithInput hparts ?_
    refine ComputableInPolyTime.allWithInput (hparts.comp (ComputableInPolyTime.fst _ _)) ?_
    let encS := encPair (encPair encQ encUnary) encUnary
    have hq : ComputableInPolyTime
        (fun s : ((((HappyColoringInstance × List ℕ) × List ℕ) × (ℕ × ℕ)) × ℕ) × ℕ => s.1.1)
        encS encQ := (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)
    have hp1 : ComputableInPolyTime
        (fun s : ((((HappyColoringInstance × List ℕ) × List ℕ) × (ℕ × ℕ)) × ℕ) × ℕ => s.1.2)
        encS encUnary := (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)
    have hp2 : ComputableInPolyTime
        (fun s : ((((HappyColoringInstance × List ℕ) × List ℕ) × (ℕ × ℕ)) × ℕ) × ℕ => s.2)
        encS encUnary := ComputableInPolyTime.snd _ _
    have hf1 : ComputableInPolyTime
        (fun s : ((((HappyColoringInstance × List ℕ) × List ℕ) × (ℕ × ℕ)) × ℕ) × ℕ =>
          mhvForced s.1.1.1.1.1 s.1.1.1.1.2 s.1.1.1.2 s.1.1.2.1 s.1.1.2.2 s.1.2)
        encS (encOption encNat) :=
      computableInPolyTime_mhvForced.comp (hq.prod hp1)
    have hf2 : ComputableInPolyTime
        (fun s : ((((HappyColoringInstance × List ℕ) × List ℕ) × (ℕ × ℕ)) × ℕ) × ℕ =>
          mhvForced s.1.1.1.1.1 s.1.1.1.1.2 s.1.1.1.2 s.1.1.2.1 s.1.1.2.2 s.2)
        encS (encOption encNat) :=
      computableInPolyTime_mhvForced.comp (hq.prod hp2)
    have hmatch : ComputableInPolyTime
        (fun s : ((((HappyColoringInstance × List ℕ) × List ℕ) × (ℕ × ℕ)) × ℕ) × ℕ =>
          match mhvForced s.1.1.1.1.1 s.1.1.1.1.2 s.1.1.1.2 s.1.1.2.1 s.1.1.2.2 s.1.2,
              mhvForced s.1.1.1.1.1 s.1.1.1.1.2 s.1.1.1.2 s.1.1.2.1 s.1.1.2.2 s.2 with
          | some c₁, some c₂ => decide (c₁ ≠ c₂)
          | _, _ => true) encS encBool :=
      (ComputableInPolyTime.bool_not.comp
        (ComputableInPolyTime.bool_and'
          (ComputableInPolyTime.bool_and'
            (ComputableInPolyTime.optionIsSome (encB := encNat) hf1)
            (ComputableInPolyTime.optionIsSome (encB := encNat) hf2))
          (ComputableInPolyTime.decide_eq' hf1 hf2))).of_enc_eq fun s => by
            dsimp only [Function.comp_apply]
            set o₁ := mhvForced s.1.1.1.1.1 s.1.1.1.1.2 s.1.1.1.2 s.1.1.2.1 s.1.1.2.2 s.1.2
            set o₂ := mhvForced s.1.1.1.1.1 s.1.1.1.1.2 s.1.1.1.2 s.1.1.2.1 s.1.1.2.2 s.2
            cases o₁ <;> cases o₂ <;> simp
    exact ComputableInPolyTime.bool_or' (ComputableInPolyTime.decide_eq' hp1 hp2) hmatch
  exact (ComputableInPolyTime.bool_and'
    (ComputableInPolyTime.bool_and'
      (ComputableInPolyTime.bool_and' (ComputableInPolyTime.bool_and' hc1 hc2) hc3) hc4)
    hc5).of_enc_eq fun _ => rfl

private theorem computableInPolyTime_mhvCodeScore :
    ComputableInPolyTime
      (fun q : ((((HappyColoringInstance × List ℕ) × List ℕ) × (ℕ × ℕ)) × List ℕ) × List ℕ =>
        mhvCodeScore q.1.1.1.1.1 q.1.1.1.1.2 q.1.1.1.2 q.2 q.1.2 q.1.1.2.1 q.1.1.2.2)
      (encPair (encPair (encPair (encPair (encPair encHappyColoringInstance (encList encNat))
        (encList encNat)) (encPair encNat encNat)) (encList encNat)) (encList encNat)) encNat := by
  unfold mhvCodeScore
  let encBase := encPair (encPair (encPair encHappyColoringInstance (encList encNat))
    (encList encNat)) (encPair encNat encNat)
  let encBI := encPair encBase (encList encNat)
  let encQ := encPair encBI (encList encNat)
  have hbi : ComputableInPolyTime
      (fun q : ((((HappyColoringInstance × List ℕ) × List ℕ) × (ℕ × ℕ)) × List ℕ) × List ℕ => q.1)
      encQ encBI := ComputableInPolyTime.fst _ _
  have hIu : ComputableInPolyTime
      (fun q : ((((HappyColoringInstance × List ℕ) × List ℕ) × (ℕ × ℕ)) × List ℕ) × List ℕ => q.2)
      encQ (encList encNat) := ComputableInPolyTime.snd _ _
  have hb : ComputableInPolyTime
      (fun q : ((((HappyColoringInstance × List ℕ) × List ℕ) × (ℕ × ℕ)) × List ℕ) × List ℕ =>
        q.1.1) encQ encBase := (ComputableInPolyTime.fst _ _).comp hbi
  have hIp : ComputableInPolyTime
      (fun q : ((((HappyColoringInstance × List ℕ) × List ℕ) × (ℕ × ℕ)) × List ℕ) × List ℕ =>
        q.1.2) encQ (encList encNat) := (ComputableInPolyTime.snd _ _).comp hbi
  have hx : ComputableInPolyTime
      (fun q : ((((HappyColoringInstance × List ℕ) × List ℕ) × (ℕ × ℕ)) × List ℕ) × List ℕ =>
        q.1.1.1.1.1) encQ encHappyColoringInstance :=
    ((ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.fst _ _).comp
      (ComputableInPolyTime.fst _ _))).comp hb
  have hX : ComputableInPolyTime
      (fun q : ((((HappyColoringInstance × List ℕ) × List ℕ) × (ℕ × ℕ)) × List ℕ) × List ℕ =>
        q.1.1.1.1.2) encQ (encList encNat) :=
    ((ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.fst _ _).comp
      (ComputableInPolyTime.fst _ _))).comp hb
  have hcode : ComputableInPolyTime
      (fun q : ((((HappyColoringInstance × List ℕ) × List ℕ) × (ℕ × ℕ)) × List ℕ) × List ℕ =>
        q.1.1.2.1) encQ encNat :=
    ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.snd _ _)).comp hb
  have hmask : ComputableInPolyTime
      (fun q : ((((HappyColoringInstance × List ℕ) × List ℕ) × (ℕ × ℕ)) × List ℕ) × List ℕ =>
        q.1.1.2.2) encQ encNat :=
    ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.snd _ _)).comp hb
  have hscoreY : ComputableInPolyTime
      (fun q : ((((HappyColoringInstance × List ℕ) × List ℕ) × (ℕ × ℕ)) × List ℕ) × List ℕ =>
        ((List.range q.1.1.1.1.2.length).filter fun i => bitAt q.1.1.2.2 i).length)
      encQ encNat := by
    refine ComputableInPolyTime.unary_to_binary.comp
      ((ComputableInPolyTime.length_list encUnary).comp
        (ComputableInPolyTime.filterWithInput
          (ComputableInPolyTime.range.comp ((ComputableInPolyTime.length_list encNat).comp hX)) ?_))
    exact computableInPolyTime_bitAt.comp
      ((hmask.comp (ComputableInPolyTime.fst _ _)).prod (ComputableInPolyTime.snd _ _))
  have hnbrAt : ComputableInPolyTime
      (fun r : (((((HappyColoringInstance × List ℕ) × List ℕ) × (ℕ × ℕ)) × List ℕ) × List ℕ) × ℕ =>
        nbrParts r.1.1.1.1.1.1.graph r.1.1.1.1.1.2 r.1.1.1.2.1 r.2)
      (encPair encQ encNat) (encList encUnary) :=
    (computableInPolyTime_nbrParts.comp
      ((((computableInPolyTime_graph.comp (hx.comp (ComputableInPolyTime.fst _ _))).prod
        (hX.comp (ComputableInPolyTime.fst _ _))).prod
        (hcode.comp (ComputableInPolyTime.fst _ _))).prod
        (ComputableInPolyTime.snd _ _))).of_enc_eq fun _ => rfl
  have hscoreIu : ComputableInPolyTime
      (fun q : ((((HappyColoringInstance × List ℕ) × List ℕ) × (ℕ × ℕ)) × List ℕ) × List ℕ =>
        (q.2.filter fun w =>
          decide ((nbrParts q.1.1.1.1.1.graph q.1.1.1.1.2 q.1.1.2.1 w).length ≤ 1)).length)
      encQ encNat :=
    ComputableInPolyTime.unary_to_binary.comp
      ((ComputableInPolyTime.length_list encNat).comp
        (ComputableInPolyTime.filterWithInput hIu
          (ComputableInPolyTime.binary_le.comp
            ((ComputableInPolyTime.unary_to_binary.comp
              ((ComputableInPolyTime.length_list encUnary).comp hnbrAt)).prod
              (ComputableInPolyTime.const 1)))))
  have hscoreIpIso : ComputableInPolyTime
      (fun q : ((((HappyColoringInstance × List ℕ) × List ℕ) × (ℕ × ℕ)) × List ℕ) × List ℕ =>
        (q.1.2.filter fun w =>
          (nbrParts q.1.1.1.1.1.graph q.1.1.1.1.2 q.1.1.2.1 w).isEmpty).length) encQ encNat :=
    ComputableInPolyTime.unary_to_binary.comp
      ((ComputableInPolyTime.length_list encNat).comp
        (ComputableInPolyTime.filterWithInput hIp
          ((ComputableInPolyTime.listIsEmpty (encA := encUnary) (encL := encList encUnary)).comp
            hnbrAt)))
  have hscoreIp : ComputableInPolyTime
      (fun q : ((((HappyColoringInstance × List ℕ) × List ℕ) × (ℕ × ℕ)) × List ℕ) × List ℕ =>
        mhvIpScore q.1.1.1.1.1 q.1.1.1.1.2 q.1.1.1.2 q.1.2 q.1.1.2.1 q.1.1.2.2) encQ encNat :=
    (computableInPolyTime_mhvIpScore.comp hbi).of_enc_eq fun _ => rfl
  exact (ComputableInPolyTime.binary_add'
    (ComputableInPolyTime.binary_add'
      (ComputableInPolyTime.binary_add' hscoreY hscoreIu) hscoreIpIso)
    hscoreIp).of_enc_eq fun _ => rfl

private theorem computableInPolyTime_tryMHVVC :
    ComputableInPolyTime tryMHVVC (encPair encHappyColoringInstance encUnary)
      (encOption encBool) := by
  unfold tryMHVVC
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
        let V := x.graph.distinctVertices
        if decide (d = 0) then some (decide (x.target ≤ V.length))
        else if decide (B < d ^ d * 2 ^ d) then none
        else
          let I := V.filter fun w => !(X.any fun u => decide (u = w))
          let Iu := I.filter fun w => !(x.precolorAt w).isSome
          let Ip := I.filter fun w => (x.precolorAt w).isSome
          let pow2 := 2 ^ d
          some ((List.range (min B (d ^ d * pow2))).any fun idx =>
            let code := idx / pow2
            let mask := idx % pow2
            mhvCodeValid x X I code mask &&
            decide (x.target ≤ mhvCodeScore x X I Iu Ip code mask)))
      (encPair encP (encList encNat)) (encOption encBool) := by
    let encQ := encPair encP (encList encNat)
    have hx' : ComputableInPolyTime (fun q : (HappyColoringInstance × ℕ) × List ℕ => q.1.1)
        encQ encHappyColoringInstance :=
      (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)
    have hB' : ComputableInPolyTime (fun q : (HappyColoringInstance × ℕ) × List ℕ => q.1.2)
        encQ encUnary :=
      (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)
    have hX' : ComputableInPolyTime (fun q : (HappyColoringInstance × ℕ) × List ℕ => q.2)
        encQ (encList encNat) := ComputableInPolyTime.snd _ _
    have hdU := (ComputableInPolyTime.length_list encNat).comp hX'
    have hdB := ComputableInPolyTime.unary_to_binary.comp hdU
    have hV := Graph.computableInPolyTime_distinctVertices.comp
      (computableInPolyTime_graph.comp hx')
    have hd0 : ComputableInPolyTime
        (fun q : (HappyColoringInstance × ℕ) × List ℕ => decide (q.2.length = 0)) encQ encBool :=
      ComputableInPolyTime.decide_eq' hdB (ComputableInPolyTime.const 0)
    have htV := ComputableInPolyTime.binary_le.comp
      ((computableInPolyTime_target.comp hx').prod
        (ComputableInPolyTime.unary_to_binary.comp
          ((ComputableInPolyTime.length_list encNat).comp hV)))
    have hpow2 := ComputableInPolyTime.binary_two_pow.comp hdU
    have hdd2 := ComputableInPolyTime.binary_mul.comp
      ((ComputableInPolyTime.binary_pow' hdB hdU).prod hpow2)
    have hBlt := ComputableInPolyTime.binary_lt.comp
      ((ComputableInPolyTime.unary_to_binary.comp hB').prod hdd2)
    refine ComputableInPolyTime.ite hd0 ((ComputableInPolyTime.optionSome _).comp htV)
      (ComputableInPolyTime.ite hBlt (ComputableInPolyTime.const none) ?_)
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
          List.range (min q.1.2 (q.2.length ^ q.2.length * 2 ^ q.2.length)))
        encQ (encList encNat) :=
      ((ComputableInPolyTime.map ComputableInPolyTime.unary_to_binary).comp
        (ComputableInPolyTime.range.comp
          (ComputableInPolyTime.binary_min_unary' hB' hdd2))).of_enc_eq
        fun _ => by simp
    refine (ComputableInPolyTime.optionSome _).comp (ComputableInPolyTime.anyWithInput hrng ?_)
    let encR := encPair encQ encNat
    have hq : ComputableInPolyTime
        (fun r : ((HappyColoringInstance × ℕ) × List ℕ) × ℕ => r.1) encR encQ :=
      ComputableInPolyTime.fst _ _
    have hidx : ComputableInPolyTime
        (fun r : ((HappyColoringInstance × ℕ) × List ℕ) × ℕ => r.2) encR encNat :=
      ComputableInPolyTime.snd _ _
    have hcode := ComputableInPolyTime.binary_div' hidx (hpow2.comp hq)
    have hmask := ComputableInPolyTime.binary_mod' hidx (hpow2.comp hq)
    have hbase := ((((hx'.comp hq).prod (hX'.comp hq)).prod (hI.comp hq)).prod
      (hcode.prod hmask))
    have hval := (computableInPolyTime_mhvCodeValid.comp hbase).of_enc_eq fun _ => rfl
    have hsc := (computableInPolyTime_mhvCodeScore.comp
      ((hbase.prod (hIp.comp hq)).prod (hIu.comp hq))).of_enc_eq fun _ => rfl
    exact (ComputableInPolyTime.bool_and' hval
      (ComputableInPolyTime.binary_le.comp
        ((computableInPolyTime_target.comp (hx'.comp hq)).prod hsc))).of_enc_eq fun _ => rfl
  exact (ComputableInPolyTime.optionElimWithInput hvc (ComputableInPolyTime.const none)
    hbranch).of_enc_eq fun p => by
      cases findVertexCoverInBudget p.1.graph p.2 <;> rfl

/-- **Theorem 2 (`MHV` half, Misra–Reddy `arXiv:1708.03853`, Theorem `\ref{th-vc}`)**:
`MaxHappyVertices` is fixed-parameter tractable when parameterized by the vertex cover number
`x.graph.vertexCoverNum` (with polynomial dependence on the number of colors `x.numColors`). -/
theorem maxHappyVertices_mem_FPT_vertexCover :
    MaxHappyVertices ∈ FPT encHappyColoringInstance fun x => x.graph.vertexCoverNum :=
  mem_FPT_of_polyTime_unaryBudget (tryBudget := tryMHVVC)
    computableInPolyTime_tryMHVVC tryMHVVC_sound
    ⟨fun τ => max (2 ^ τ) (τ ^ τ * 2 ^ τ), tryMHVVC_complete⟩

end

end Papers.arxiv_1708_03853
