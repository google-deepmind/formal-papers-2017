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
public import Papers.arxiv_1708_03853.CliqueModulatorLemma
public import Papers.arxiv_1708_03853.CliqueModulatorMHVCaseA

import CslibFrontier.Computability.Complexity.Problems.Clique
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option

/-!
# Theorem 3 (MHV): FPT Algorithm Parameterized by Clique Modulator

This module formalizes the `MHV` half of Theorem 3 of Misra–Reddy (`arXiv:1708.03853`), showing
that `MaxHappyVertices` is fixed-parameter tractable when parameterized by the clique modulator
number `cliqueModulatorNum x.graph` (with polynomial dependence on `x.numColors`).

Given a clique modulator `X` of size `d` (with clique complement `C = V \ X`), any optimal
coloring falls into one of two cases:
- **Case A** (`CliqueModulatorMHVCaseA`): No vertex of `C` is happy; search `(code, mask)` on `X`.
- **Case B**: At least one vertex of `C` is happy, forcing all of `C` to share one color `a` from
  `candidateColors x`; guessing the color partition `code` on `X` and which part `pC` (if any)
  receives color `a` determines the exact happiness of every vertex in `X` and `C`.

## Main results

* `Papers.arxiv_1708_03853.maxHappyVertices_mem_FPT_cliqueModulator`: Theorem 3 (`MHV` half).

## References

* Neeldhara Misra, I. Vinod Reddy, *The Parameterized Complexity of Happy Colorings*,
  arXiv:1708.03853 (2017), Theorem 3.
-/

namespace Papers.arxiv_1708_03853

open Cslib.Complexity Turing.MultiTapeTM

public section

/-! ### 1. Case-B definitions and budgeted clique-modulator `MHV` decider -/

/-- Case B validity: all of `C` gets color `a`, `X` has partition `code`, and `pC` is either an
active part `< X.length` receiving color `a` or `X.length` (meaning no part of `X` gets `a`). -/
private def mhvCliqueValidB (x : HappyColoringInstance) (X : List ℕ)
    (a code pC : ℕ) : Bool :=
  let d := X.length
  let parts := activeParts d code
  mheCodeValid x X code &&
  if decide (pC = d) then
    decide (parts.length + 1 ≤ x.numColors) &&
    parts.all fun p => decide (mheForced x X code p ≠ some a)
  else
    parts.any (fun p => decide (p = pC)) &&
    (!(mheForced x X code pC).isSome || decide (mheForced x X code pC = some a)) &&
    parts.all fun p => decide (p = pC) || decide (mheForced x X code p ≠ some a)

/-- Case B exact happy-vertex count when all of `C` has color `a` and `X` follows `(code, pC)`. -/
private def mhvCliqueScoreB (G : Graph) (X C : List ℕ) (code pC : ℕ) : ℕ :=
  let d := X.length
  let scoreX := ((List.range d).filter fun i =>
    let pi := partOf d code i
    ((List.range d).all fun j =>
      !G.adjBool (X.getD i 0) (X.getD j 0) || decide (partOf d code j = pi)) &&
    (C.all fun w => !G.adjBool (X.getD i 0) w || decide (pi = pC))).length
  let scoreC := (C.filter fun w =>
    (List.range d).all fun i =>
      !G.adjBool w (X.getD i 0) || decide (partOf d code i = pC)).length
  scoreX + scoreC

/-- Budgeted `MHV` decider parameterized by clique modulator number. -/
private def tryMHVClique (p : HappyColoringInstance × ℕ) : Option Bool :=
  let x := p.1
  let B := p.2
  if !validPrecolors x then some false
  else
    match findVertexCoverInBudget x.graph.compl B with
    | none => none
    | some X =>
      let d := X.length
      let V := x.graph.distinctVertices
      if decide (d = 0) then
        some (decide (x.target = 0) ||
          (decide (x.target ≤ V.length) && decide ((precolorUsedColors x).length ≤ 1)))
      else if decide (B < d ^ d * 2 ^ d) then none
      else
        let C := V.filter fun w => !(X.any fun u => decide (u = w))
        let okA := mhvCliqueTryA x X C B
        let okB := (candidateColors x).any fun a =>
          (C.all fun w => !(x.precolorAt w).isSome || decide (x.precolorAt w = some a)) &&
          (List.range (min B (d ^ d))).any fun code =>
            (List.range (d + 1)).any fun pC =>
              mhvCliqueValidB x X a code pC &&
              decide (x.target ≤ mhvCliqueScoreB x.graph X C code pC)
        some (okA || okB)

/-! ### 2. Soundness and completeness of `tryMHVClique` -/

private theorem tryMHVClique_sound (x : HappyColoringInstance) (B : ℕ) (b : Bool)
    (hb : tryMHVClique (x, B) = some b) : b = true ↔ x ∈ MaxHappyVertices := by
  classical
  unfold tryMHVClique at hb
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
    cases hfc : findVertexCoverInBudget x.graph.compl B with
    | none => rw [hfc] at hb; cases hb
    | some X =>
      rw [hfc] at hb
      dsimp only at hb
      obtain ⟨hX_nodup, hXV', hcov⟩ := findVertexCoverInBudget_sound hfc
      have hXV : ∀ u ∈ X, u ∈ x.graph.vertices := fun u hu => by
        simpa [Graph.compl] using hXV' u hu
      have hvp' := (validPrecolors_eq_true_iff x).mp hvp
      set V := x.graph.distinctVertices
      by_cases hd0 : X.length = 0
      · have hXnil : X = [] := List.eq_nil_of_length_eq_zero hd0
        have hb' : b = (decide (x.target = 0) ||
            (decide (x.target ≤ V.length) && decide ((precolorUsedColors x).length ≤ 1))) := by
          simpa only [hd0, decide_true, ↓reduceIte, Option.some.injEq] using hb.symm
        rw [hb']
        simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
        have hcliqueV : ∀ u ∈ x.graph.vertices, ∀ v ∈ x.graph.vertices,
            u ≠ v → x.graph.toSimpleGraph.Adj u v := by
          intro u hu v hv hne
          by_contra hna
          have hadjC : x.graph.compl.toSimpleGraph.Adj u v :=
            (Graph.compl_adj_iff hu hv).mpr ⟨hne, hna⟩
          rcases hcov u (by simpa [Graph.compl] using hu)
              v (by simpa [Graph.compl] using hv) hadjC with h | h <;> rw [hXnil] at h <;> cases h
        have hcardV : Fintype.card {v // v ∈ x.graph.vertices} = V.length :=
          (Graph.card_vertexSubtype x.graph).trans (Graph.length_distinctVertices x.graph).symm
        constructor
        · rintro (ht0 | ⟨htle, hused1⟩)
          · by_cases hVnil : x.graph.vertices = []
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
          · by_cases hVnil : x.graph.vertices = []
            · have hempty : ∀ v : {v // v ∈ x.graph.vertices}, False := fun ⟨_, hv⟩ => by
                rw [hVnil] at hv; cases hv
              have hlen0 : V.length = 0 := by
                rw [← hcardV]
                exact Fintype.card_eq_zero_iff.mpr ⟨hempty⟩
              exact ⟨fun v => (hempty v).elim, fun v => (hempty v).elim, by omega⟩
            · have hpos : 0 < x.numColors := hvp'.1 hVnil
              let col0 : ℕ := (precolorUsedColors x).headD 0
              have hcol0_lt : col0 < x.numColors := by
                cases hu : precolorUsedColors x with
                | nil => simpa [col0, hu] using hpos
                | cons a t =>
                  simp only [col0, hu, List.headD_cons]
                  obtain ⟨v, hv, hpc⟩ := mem_precolorUsedColors_iff.mp (hu ▸ List.mem_cons_self)
                  exact hvp'.2 v hv a hpc
              let c : {v // v ∈ x.graph.vertices} → Fin x.numColors := fun _ => ⟨col0, hcol0_lt⟩
              refine ⟨c, fun v col hpc => ?_, ?_⟩
              · have hmem : col ∈ precolorUsedColors x :=
                  mem_precolorUsedColors_iff.mpr ⟨v.1, v.2, hpc⟩
                cases hu : precolorUsedColors x with
                | nil => rw [hu] at hmem; cases hmem
                | cons a t =>
                  rw [hu] at hused1 hmem
                  simp only [List.length_cons] at hused1
                  have ht : t = [] := List.eq_nil_of_length_eq_zero (by omega)
                  subst ht
                  have hca : col = a := List.mem_singleton.mp hmem
                  simp only [c, col0, hu, List.headD_cons, hca]
              · have hall : happyVertices x.graph.induced c = Finset.univ := by
                  ext v; simp only [mem_happyVertices, Finset.mem_univ, iff_true]
                  intro _ _; rfl
                rw [← card_happyVertices, hall, Finset.card_univ, hcardV]
                exact htle
        · rintro ⟨c, hext, hcnt⟩
          by_cases ht0 : x.target = 0
          · exact Or.inl ht0
          · right
            have hleV : x.target ≤ V.length := by
              have := happyVertexCount_le_card x.graph.induced c
              omega
            refine ⟨hleV, ?_⟩
            have hpos_hap : 0 < (happyVertices x.graph.induced c).card := by
              rw [card_happyVertices]; omega
            obtain ⟨v₀, hv₀⟩ := Finset.card_pos.mp hpos_hap
            have hv₀_hap := mem_happyVertices.mp hv₀
            have hall_eq : ∀ u : {v // v ∈ x.graph.vertices}, c u = c v₀ := by
              intro u
              by_cases heq : u = v₀
              · rw [heq]
              · exact hv₀_hap u (Graph.induced_adj.mpr
                  (hcliqueV v₀.1 v₀.2 u.1 u.2 (fun h => heq (Subtype.ext h.symm))))
            have hsub : (precolorUsedColors x).toFinset ⊆ {(c v₀).1} := by
              intro col hcol
              obtain ⟨u, hu, hpc⟩ := mem_precolorUsedColors_iff.mp (List.mem_toFinset.mp hcol)
              rw [Finset.mem_singleton, ← hext ⟨u, hu⟩ col hpc, hall_eq ⟨u, hu⟩]
            calc (precolorUsedColors x).length
                = (precolorUsedColors x).toFinset.card :=
                  (List.toFinset_card_of_nodup (nodup_precolorUsedColors x)).symm
              _ ≤ ({(c v₀).1} : Finset ℕ).card := Finset.card_le_card hsub
              _ = 1 := Finset.card_singleton _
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
          have hBge_dd : X.length ^ X.length ≤ B := by
            have h2pos : 1 ≤ 2 ^ X.length := Nat.one_le_two_pow
            have : X.length ^ X.length * 1 ≤ X.length ^ X.length * 2 ^ X.length :=
              Nat.mul_le_mul_left _ h2pos
            omega
          have hminB : min B (X.length ^ X.length) = X.length ^ X.length := Nat.min_eq_right hBge_dd
          simp only [hB, decide_false, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hb
          set C := V.filter fun w => !(X.any fun u => decide (u = w))
          have hC_nodup : C.Nodup := x.graph.nodup_distinctVertices.filter _
          have hCV : ∀ w ∈ C, w ∈ x.graph.vertices := fun w hw =>
            Graph.mem_distinctVertices.mp (List.mem_filter.mp hw).1
          have hdisj_XC : ∀ u ∈ X, u ∉ C := fun u hu hC => by
            have h := (List.mem_filter.mp hC).2
            have hany : X.any (fun a => decide (a = u)) = true :=
              List.any_eq_true.mpr ⟨u, hu, decide_eq_true rfl⟩
            simp [hany] at h
          have hmemC_of_notX : ∀ v ∈ x.graph.vertices, v ∉ X → v ∈ C := fun v hv hvX => by
            rw [List.mem_filter]
            refine ⟨Graph.mem_distinctVertices.mpr hv, ?_⟩
            simp only [Bool.not_eq_true', List.any_eq_false, decide_eq_true_eq]
            intro u hu heq; exact hvX (heq ▸ hu)
          have hC_clique : ∀ u ∈ C, ∀ v ∈ C, u ≠ v → x.graph.toSimpleGraph.Adj u v := by
            intro u hu v hv hne
            by_contra hna
            have hadjC : x.graph.compl.toSimpleGraph.Adj u v :=
              (Graph.compl_adj_iff (hCV u hu) (hCV v hv)).mpr ⟨hne, hna⟩
            rcases hcov u (by simpa [Graph.compl] using hCV u hu)
                v (by simpa [Graph.compl] using hCV v hv) hadjC with h | h
            · exact hdisj_XC u h hu
            · exact hdisj_XC v h hv
          have hb_iff : b = true ↔
              mhvCliqueTryA x X C B = true ∨
              (∃ a ∈ candidateColors x,
                (∀ w ∈ C, ∀ col, x.precolorAt w = some col → col = a) ∧
                ∃ code < X.length ^ X.length, ∃ pC < X.length + 1,
                  mhvCliqueValidB x X a code pC = true ∧
                  x.target ≤ mhvCliqueScoreB x.graph X C code pC) := by
            rw [← hb]
            simp only [Bool.or_eq_true, List.any_eq_true, List.mem_range, hminB,
              Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.not_eq_true']
            constructor
            · rintro (hA | ⟨a, ha, hCpre, code, hcode, pC, hpC, hval, hsc⟩)
              · exact Or.inl hA
              · right
                refine ⟨a, ha, fun w hw col hpc => ?_, code, hcode, pC, hpC, hval, hsc⟩
                rcases hCpre w hw with hnone | hsome
                · simp [hpc] at hnone
                · exact Option.some.inj (hpc.symm.trans hsome)
            · rintro (hA | ⟨a, ha, hCpre, code, hcode, pC, hpC, hval, hsc⟩)
              · exact Or.inl hA
              · right
                refine ⟨a, ha, fun w hw => ?_, code, hcode, pC, hpC, hval, hsc⟩
                cases hpc : x.precolorAt w with
                | none => exact Or.inl rfl
                | some col => exact Or.inr (by rw [hCpre w hw col hpc])
          rw [hb_iff]
          constructor
          · rintro (hA | ⟨a, ha_cand, hCpre, code, _, pC, _, hval, htarget⟩)
            · exact mhvCliqueTryA_sound hd hvp hX_nodup hXV hCV hmemC_of_notX hBge hA
            · -- Soundness of Case B.
              have ha_lt : a < x.numColors := candidateColors_lt hvp'.2 ha_cand
              set aFin : Fin x.numColors := ⟨a, ha_lt⟩
              unfold mhvCliqueValidB at hval
              dsimp only at hval
              have ⟨hmhe_ok, hbr⟩ := Bool.and_eq_true_iff.mp hval
              obtain ⟨φ₀, hφ₀_inj, hφ₀_pre, _⟩ := mhePreCrossScore_attain hd List.nodup_nil hXV
                (fun _ h => by cases h) hvp (fun _ h => by cases h) hmhe_ok
              have hmhe_len : (activeParts X.length code).length ≤ x.numColors := by
                have hinj : Set.InjOn φ₀ ((activeParts X.length code).toFinset : Set ℕ) :=
                  fun p₁ h₁ p₂ h₂ heq => hφ₀_inj p₁ (List.mem_toFinset.mp h₁)
                    p₂ (List.mem_toFinset.mp h₂) heq
                calc (activeParts X.length code).length
                    = (activeParts X.length code).toFinset.card :=
                      (List.toFinset_card_of_nodup (nodup_activeParts _ _)).symm
                  _ = ((activeParts X.length code).toFinset.image φ₀).card :=
                      (Finset.card_image_of_injOn hinj).symm
                  _ ≤ Finset.univ.card := Finset.card_le_univ _
                  _ = x.numColors := Fintype.card_fin _
              have hforc_lt : ∀ p ∈ activeParts X.length code, ∀ col,
                  mheForced x X code p = some col → col < x.numColors := by
                intro p _ col hforc
                obtain ⟨i, hi, _, hpc⟩ := mheForced_of_mem hforc
                have hXi := hXV (X.getD i 0)
                  (by rw [list_getD_eq_getElem _ _ _ hi]; exact List.getElem_mem hi)
                exact hvp'.2 _ hXi col hpc
              have hforc_inj : ∀ p₁ ∈ activeParts X.length code, ∀ p₂ ∈ activeParts X.length code,
                  ∀ col, mheForced x X code p₁ = some col → mheForced x X code p₂ = some col →
                    p₁ = p₂ := by
                intro p₁ hp₁ p₂ hp₂ col hc1 hc2
                obtain ⟨i₁, hi₁, hpi₁, hpc₁⟩ := mheForced_of_mem hc1
                obtain ⟨i₂, hi₂, hpi₂, hpc₂⟩ := mheForced_of_mem hc2
                have hv1 : (φ₀ p₁).1 = col := hpi₁ ▸ hφ₀_pre i₁ hi₁ col hpc₁
                have hv2 : (φ₀ p₂).1 = col := hpi₂ ▸ hφ₀_pre i₂ hi₂ col hpc₂
                exact hφ₀_inj p₁ hp₁ p₂ hp₂ (Fin.ext (hv1.trans hv2.symm))
              let pCOpt : Option ℕ := if pC = X.length then none else some pC
              obtain ⟨φ, _, hφ_fix, hφ_a⟩ := exists_partColoring_caseB (nodup_activeParts _ _)
                (mheForced x X code) hforc_lt hforc_inj aFin pCOpt
                (fun p₀ hp₀ => by
                  by_cases heq : pC = X.length
                  · simp only [pCOpt, heq, ↓reduceIte] at hp₀; cases hp₀
                  · simp only [pCOpt, heq, ↓reduceIte, Option.some.injEq] at hp₀
                    subst hp₀
                    simp only [heq, decide_false, Bool.false_eq_true, ↓reduceIte,
                      Bool.and_eq_true, List.any_eq_true, decide_eq_true_eq] at hbr
                    obtain ⟨p, hp, rfl⟩ := hbr.1.1
                    exact hp)
                (fun hnone => by
                  by_cases heq : pC = X.length
                  · simp only [heq, decide_true, ↓reduceIte, Bool.and_eq_true,
                      decide_eq_true_eq, List.all_eq_true] at hbr
                    exact hbr
                  · simp only [pCOpt, heq, ↓reduceIte] at hnone; cases hnone)
                (fun p₀ hp₀ => by
                  by_cases heq : pC = X.length
                  · simp only [pCOpt, heq, ↓reduceIte] at hp₀; cases hp₀
                  · simp only [pCOpt, heq, ↓reduceIte, Option.some.injEq] at hp₀
                    subst hp₀
                    simp only [heq, decide_false, Bool.false_eq_true, ↓reduceIte,
                      Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
                      decide_eq_true_eq, List.all_eq_true] at hbr
                    refine ⟨hmhe_len, fun col hcol => ?_, fun p hp hne => ?_⟩
                    · rcases hbr.1.2 with hnone | hsome
                      · simp [hcol] at hnone
                      · exact Option.some.inj (hcol.symm.trans hsome)
                    · exact (hbr.2 p hp).resolve_left hne)
              have hφ_eq_a : ∀ p ∈ activeParts X.length code, φ p = aFin ↔ p = pC := by
                intro p hp
                rw [hφ_a p hp]
                by_cases heq : pC = X.length
                · have hplt : p < X.length := by
                    obtain ⟨i, hi, rfl⟩ := (mem_activeParts_iff hd).mp hp
                    exact partOf_lt hd code i
                  simp only [pCOpt, heq, ↓reduceIte]
                  constructor
                  · intro h; cases h
                  · intro h; omega
                · simp only [pCOpt, heq, ↓reduceIte, Option.some.injEq]
              let fc : ℕ → Fin x.numColors := fun v =>
                if v ∈ X then φ (partOf X.length code (X.idxOf v)) else aFin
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
                  have hpmem : partOf X.length code i ∈ activeParts X.length code :=
                    (mem_activeParts_iff hd).mpr ⟨i, hi, rfl⟩
                  have hforc : mheForced x X code (partOf X.length code i) = some col := by
                    have hsome : (mheForced x X code (partOf X.length code i)).isSome = true :=
                      mheForced_isSome_iff.mpr ⟨i, hi, rfl, by rw [hget, hpc]; rfl⟩
                    obtain ⟨c₀, hc₀⟩ := Option.isSome_iff_exists.mp hsome
                    obtain ⟨j, hj, hpj, hpcj⟩ := mheForced_of_mem hc₀
                    have h1 := hφ₀_pre i hi col (hget ▸ hpc)
                    have h2 := hφ₀_pre j hj c₀ hpcj
                    rw [hpj] at h2
                    exact hc₀.trans (congrArg some (h2.symm.trans h1))
                  exact hφ_fix _ hpmem col hforc
                · have hvC : v.1 ∈ C := hmemC_of_notX v.1 v.2 hvX
                  simp only [fc, hvX, ↓reduceIte]
                  exact (hCpre v.1 hvC col hpc).symm
              refine ⟨c, hext, ?_⟩
              let setX : Finset {v // v ∈ x.graph.vertices} :=
                Finset.univ.filter fun v => ∃ i < X.length, X.getD i 0 = v.1 ∧
                  (∀ j < X.length, x.graph.adjBool (X.getD i 0) (X.getD j 0) = true →
                    partOf X.length code j = partOf X.length code i) ∧
                  (∀ w ∈ C, x.graph.adjBool (X.getD i 0) w = true → partOf X.length code i = pC)
              let setC : Finset {v // v ∈ x.graph.vertices} :=
                Finset.univ.filter fun v => v.1 ∈ C ∧
                  (∀ i < X.length, x.graph.adjBool v.1 (X.getD i 0) = true →
                    partOf X.length code i = pC)
              have hX_hap : setX ⊆ happyVertices x.graph.induced c := by
                intro v hv
                obtain ⟨i, hi, hXi, hnbrX, hnbrC⟩ := (Finset.mem_filter.mp hv).2
                rw [mem_happyVertices]
                intro u hadj
                have hadjG : x.graph.toSimpleGraph.Adj v.1 u.1 := Graph.induced_adj.mp hadj
                change fc u.1 = fc v.1
                rw [← hXi, hfc_X i hi]
                by_cases huX : u.1 ∈ X
                · obtain ⟨j, hj, hXj⟩ := List.mem_iff_getElem.mp huX
                  have hgetJ : X.getD j 0 = u.1 := by rw [list_getD_eq_getElem _ _ _ hj, hXj]
                  rw [← hgetJ, hfc_X j hj]
                  have hadjB : x.graph.adjBool (X.getD i 0) (X.getD j 0) = true :=
                    (x.graph.adjBool_eq_true_iff _ _).mpr (by rw [hXi, hgetJ]; exact hadjG)
                  exact congrArg φ (hnbrX j hj hadjB)
                · have huC : u.1 ∈ C := hmemC_of_notX u.1 u.2 huX
                  have hadjB : x.graph.adjBool (X.getD i 0) u.1 = true :=
                    (x.graph.adjBool_eq_true_iff _ _).mpr (by rw [hXi]; exact hadjG)
                  simp only [fc, huX, ↓reduceIte]
                  exact ((hφ_eq_a _ ((mem_activeParts_iff hd).mpr ⟨i, hi, rfl⟩)).mpr
                    (hnbrC u.1 huC hadjB)).symm
              have hC_hap : setC ⊆ happyVertices x.graph.induced c := by
                intro v hv
                obtain ⟨hvC, hnbrX⟩ := (Finset.mem_filter.mp hv).2
                rw [mem_happyVertices]
                intro u hadj
                have hvX : v.1 ∉ X := fun h => hdisj_XC v.1 h hvC
                have hadjG : x.graph.toSimpleGraph.Adj v.1 u.1 := Graph.induced_adj.mp hadj
                change fc u.1 = fc v.1
                have hfcv : fc v.1 = aFin := by simp only [fc, hvX, ↓reduceIte]
                rw [hfcv]
                by_cases huX : u.1 ∈ X
                · obtain ⟨i, hi, hXi⟩ := List.mem_iff_getElem.mp huX
                  have hgetI : X.getD i 0 = u.1 := by rw [list_getD_eq_getElem _ _ _ hi, hXi]
                  rw [← hgetI, hfc_X i hi]
                  have hadjB : x.graph.adjBool v.1 (X.getD i 0) = true :=
                    (x.graph.adjBool_eq_true_iff _ _).mpr (by rw [hgetI]; exact hadjG)
                  exact (hφ_eq_a _ ((mem_activeParts_iff hd).mpr ⟨i, hi, rfl⟩)).mpr
                    (hnbrX i hi hadjB)
                · simp only [fc, huX, ↓reduceIte]
              have hdisj_SC : Disjoint setX setC := by
                rw [Finset.disjoint_left]
                intro v h1 h2
                obtain ⟨i, hi, hXi, _, _⟩ := (Finset.mem_filter.mp h1).2
                have hvX : v.1 ∈ X := by
                  rw [← hXi, list_getD_eq_getElem _ _ _ hi]; exact List.getElem_mem hi
                exact hdisj_XC v.1 hvX (Finset.mem_filter.mp h2).2.1
              have hcard_SC : setX.card + setC.card = mhvCliqueScoreB x.graph X C code pC := by
                unfold mhvCliqueScoreB
                dsimp only
                congr 1
                · rw [← List.toFinset_card_of_nodup (List.nodup_range.filter _)]
                  symm
                  refine Finset.card_bij
                    (fun i hi =>
                      let hlt := List.mem_range.mp (List.mem_filter.mp (List.mem_toFinset.mp hi)).1
                      ⟨X.getD i 0, hXV _ (by
                        rw [list_getD_eq_getElem _ _ _ hlt]; exact List.getElem_mem hlt)⟩) ?_ ?_ ?_
                  · intro i hi
                    have hf := List.mem_filter.mp (List.mem_toFinset.mp hi)
                    simp only [List.mem_range, Bool.and_eq_true, List.all_eq_true,
                      Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hf
                    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, i, hf.1, rfl,
                      fun j hj ha => (hf.2.1 j hj).resolve_left (by rw [ha]; decide),
                      fun w hw ha => (hf.2.2 w hw).resolve_left (by rw [ha]; decide)⟩
                  · intro i₁ h₁ i₂ h₂ heq
                    have hlt1 := List.mem_range.mp (List.mem_filter.mp (List.mem_toFinset.mp h₁)).1
                    have hlt2 := List.mem_range.mp (List.mem_filter.mp (List.mem_toFinset.mp h₂)).1
                    have hv : X.getD i₁ 0 = X.getD i₂ 0 := congrArg Subtype.val heq
                    rw [list_getD_eq_getElem _ _ _ hlt1, list_getD_eq_getElem _ _ _ hlt2] at hv
                    exact (List.Nodup.getElem_inj_iff hX_nodup).mp hv
                  · intro v hv
                    obtain ⟨i, hi, hXi, h1, h2⟩ := (Finset.mem_filter.mp hv).2
                    refine ⟨i, List.mem_toFinset.mpr (List.mem_filter.mpr
                      ⟨List.mem_range.mpr hi, ?_⟩), Subtype.ext hXi⟩
                    simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range,
                      Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq]
                    refine ⟨fun j hj => ?_, fun w hw => ?_⟩
                    · by_cases ha : x.graph.adjBool (X.getD i 0) (X.getD j 0) = true
                      · exact Or.inr (h1 j hj ha)
                      · exact Or.inl (Bool.eq_false_iff.mpr ha)
                    · by_cases ha : x.graph.adjBool (X.getD i 0) w = true
                      · exact Or.inr (h2 w hw ha)
                      · exact Or.inl (Bool.eq_false_iff.mpr ha)
                · rw [← List.toFinset_card_of_nodup (hC_nodup.filter _)]
                  symm
                  refine Finset.card_bij
                    (fun w hw => ⟨w, hCV w (List.mem_filter.mp (List.mem_toFinset.mp hw)).1⟩)
                    ?_ ?_ ?_
                  · intro w hw
                    have hf := List.mem_filter.mp (List.mem_toFinset.mp hw)
                    simp only [List.all_eq_true, List.mem_range, Bool.or_eq_true,
                      Bool.not_eq_true', decide_eq_true_eq] at hf
                    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf.1,
                      fun i hi ha => (hf.2 i hi).resolve_left (by rw [ha]; decide)⟩
                  · intro _ _ _ _ heq; exact congrArg Subtype.val heq
                  · intro v hv
                    obtain ⟨hvC, h1⟩ := (Finset.mem_filter.mp hv).2
                    refine ⟨v.1, List.mem_toFinset.mpr (List.mem_filter.mpr ⟨hvC, ?_⟩),
                      Subtype.ext rfl⟩
                    simp only [List.all_eq_true, List.mem_range, Bool.or_eq_true,
                      Bool.not_eq_true', decide_eq_true_eq]
                    intro i hi
                    by_cases ha : x.graph.adjBool v.1 (X.getD i 0) = true
                    · exact Or.inr (h1 i hi ha)
                    · exact Or.inl (Bool.eq_false_iff.mpr ha)
              have hle := Finset.card_le_card (Finset.union_subset hX_hap hC_hap)
              rw [card_happyVertices, Finset.card_union_of_disjoint hdisj_SC, hcard_SC] at hle
              omega
          · -- Completeness: split on whether any vertex in `C` is happy.
            rintro ⟨c, hext, hcnt⟩
            by_cases hChap : ∃ v₀ : {v // v ∈ x.graph.vertices},
                v₀.1 ∈ C ∧ IsHappyVertex x.graph.induced c v₀
            · -- Case B completeness.
              right
              obtain ⟨v₀, hv₀C, hv₀_hap⟩ := hChap
              have hallC : ∀ v : {v // v ∈ x.graph.vertices}, v.1 ∈ C → c v = c v₀ := by
                intro v hvC
                by_cases heq : v = v₀
                · rw [heq]
                · exact hv₀_hap v (Graph.induced_adj.mpr
                    (hC_clique v₀.1 hv₀C v.1 hvC (fun h => heq (Subtype.ext h.symm))))
              obtain ⟨a, ha_cand, σ, hσ_a₀, hσ_fix⟩ := exists_candidateColor_perm (c v₀)
              let c' : {v // v ∈ x.graph.vertices} → Fin x.numColors := σ ∘ c
              have hext' : x.ExtendsPrecoloring c' := by
                intro v col hpc
                have hlt : col < x.numColors := hvp'.2 v.1 v.2 col hpc
                have hcv : c v = ⟨col, hlt⟩ := Fin.ext (hext v col hpc)
                simp only [c', Function.comp_apply, hcv, hσ_fix v.1 v.2 col hpc hlt]
              have hcnt' : x.target ≤ happyVertexCount x.graph.induced c' :=
                hcnt.trans (happyVertexCount_le_comp x.graph.induced c σ)
              have hc'_C : ∀ v : {v // v ∈ x.graph.vertices}, v.1 ∈ C → (c' v).1 = a := by
                intro v hvC
                simp only [c', Function.comp_apply, hallC v hvC, hσ_a₀]
              have hCpre : ∀ w ∈ C, ∀ col, x.precolorAt w = some col → col = a := by
                intro w hw col hpc
                rw [← hext' ⟨w, hCV w hw⟩ col hpc, hc'_C ⟨w, hCV w hw⟩ hw]
              let fc : ℕ → Fin x.numColors := fun v =>
                if hv : v ∈ x.graph.vertices then c' ⟨v, hv⟩ else ⟨0, hℓpos⟩
              obtain ⟨code, hcode_lt, hcode_eq⟩ := exists_code_for_coloring hd fc
              have hcode_c : ∀ i (hi : i < X.length) j (hj : j < X.length),
                  partOf X.length code i = partOf X.length code j ↔
                    c' ⟨X.getD i 0, hXV _ (by
                      rw [list_getD_eq_getElem _ _ _ hi]; exact List.getElem_mem hi)⟩ =
                    c' ⟨X.getD j 0, hXV _ (by
                      rw [list_getD_eq_getElem _ _ _ hj]; exact List.getElem_mem hj)⟩ := by
                intro i hi j hj
                have h1 := hXV (X.getD i 0)
                  (by rw [list_getD_eq_getElem _ _ _ hi]; exact List.getElem_mem hi)
                have h2 := hXV (X.getD j 0)
                  (by rw [list_getD_eq_getElem _ _ _ hj]; exact List.getElem_mem hj)
                simpa only [fc, h1, h2, ↓reduceDIte] using hcode_eq i hi j hj
              obtain ⟨hmhe_ok, φ, hφ_at, hφ_inj, hφ_fix⟩ :=
                mheCodeValid_of_coloring hd hXV c' hext' hcode_c
              set parts := activeParts X.length code
              set aFin : Fin x.numColors := ⟨a, candidateColors_lt hvp'.2 ha_cand⟩
              let pC : ℕ :=
                if h : ∃ p ∈ parts, φ p = aFin then h.choose else X.length
              have hpC_lt : pC < X.length + 1 := by
                dsimp only [pC]
                split_ifs with hex
                · obtain ⟨i, hi, hpeq⟩ := (mem_activeParts_iff hd).mp hex.choose_spec.1
                  have := partOf_lt hd code i
                  omega
                · omega
              have hφ_eq_a : ∀ p ∈ parts, φ p = aFin ↔ p = pC := by
                intro p hp
                dsimp only [pC]
                split_ifs with hex
                · constructor
                  · intro hφa; exact hφ_inj p hp hex.choose hex.choose_spec.1
                      (hφa.trans hex.choose_spec.2.symm)
                  · rintro rfl; exact hex.choose_spec.2
                · constructor
                  · intro hφa; exact absurd ⟨p, hp, hφa⟩ hex
                  · intro heq
                    obtain ⟨i, hi, rfl⟩ := (mem_activeParts_iff hd).mp hp
                    have := partOf_lt hd code i
                    omega
              have hvalB : mhvCliqueValidB x X a code pC = true := by
                unfold mhvCliqueValidB
                dsimp only
                rw [hmhe_ok, Bool.true_and]
                by_cases hpd : pC = X.length
                · simp only [hpd, decide_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq,
                    List.all_eq_true]
                  have ha_notin : aFin ∉ parts.toFinset.image φ := by
                    intro hmem
                    obtain ⟨p, hp, hφa⟩ := Finset.mem_image.mp hmem
                    have hpeq := (hφ_eq_a p (List.mem_toFinset.mp hp)).mp hφa
                    obtain ⟨i, hi, rfl⟩ := (mem_activeParts_iff hd).mp (List.mem_toFinset.mp hp)
                    have := partOf_lt hd code i
                    omega
                  refine ⟨?_, fun p hp hforc => ?_⟩
                  · have hcard : (parts.toFinset.image φ).card + 1 ≤ x.numColors := by
                      have hsub : insert aFin (parts.toFinset.image φ) ⊆ Finset.univ :=
                        Finset.subset_univ _
                      have := Finset.card_le_card hsub
                      rw [Finset.card_insert_of_notMem ha_notin, Finset.card_univ,
                        Fintype.card_fin] at this
                      exact this
                    have hinj : Set.InjOn φ (parts.toFinset : Set ℕ) :=
                      fun p₁ h₁ p₂ h₂ heq => hφ_inj p₁ (List.mem_toFinset.mp h₁)
                        p₂ (List.mem_toFinset.mp h₂) heq
                    rw [Finset.card_image_of_injOn hinj,
                      List.toFinset_card_of_nodup (nodup_activeParts _ _)] at hcard
                    exact hcard
                  · have hφa : φ p = aFin := Fin.ext (hφ_fix p hp a hforc)
                    have hpeq := (hφ_eq_a p hp).mp hφa
                    obtain ⟨i, hi, rfl⟩ := (mem_activeParts_iff hd).mp hp
                    have := partOf_lt hd code i
                    omega
                · have hpC_mem : pC ∈ parts := by
                    dsimp only [pC] at hpd ⊢
                    split_ifs at hpd ⊢ with hex
                    · exact hex.choose_spec.1
                    · exact absurd rfl hpd
                  simp only [hpd, decide_false, Bool.false_eq_true, ↓reduceIte,
                    Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
                    List.any_eq_true, List.all_eq_true, decide_eq_true_eq]
                  refine ⟨⟨⟨pC, hpC_mem, rfl⟩, ?_⟩, fun p hp => ?_⟩
                  · cases hf : mheForced x X code pC with
                    | none => exact Or.inl rfl
                    | some col =>
                      right
                      have h1 := hφ_fix pC hpC_mem col hf
                      have h2 : (φ pC).1 = a := congrArg Fin.val ((hφ_eq_a pC hpC_mem).mpr rfl)
                      exact congrArg some (h1.symm.trans h2)
                  · by_cases hpeq : p = pC
                    · exact Or.inl hpeq
                    · right
                      intro hforc
                      have hφa : φ p = aFin := Fin.ext (hφ_fix p hp a hforc)
                      exact hpeq ((hφ_eq_a p hp).mp hφa)
              refine ⟨a, ha_cand, hCpre, code, hcode_lt, pC, hpC_lt, hvalB, ?_⟩
              let H := happyVertices x.graph.induced c'
              let HX := H.filter fun v => v.1 ∈ X
              let HC := H.filter fun v => v.1 ∈ C
              have hH_sub : H ⊆ HX ∪ HC := by
                intro v hv
                rw [Finset.mem_union]
                by_cases hvX : v.1 ∈ X
                · exact Or.inl (Finset.mem_filter.mpr ⟨hv, hvX⟩)
                · exact Or.inr (Finset.mem_filter.mpr ⟨hv, hmemC_of_notX v.1 v.2 hvX⟩)
              have hHX_le : HX.card ≤ ((List.range X.length).filter fun i =>
                  let pi := partOf X.length code i
                  ((List.range X.length).all fun j =>
                    !x.graph.adjBool (X.getD i 0) (X.getD j 0) ||
                    decide (partOf X.length code j = pi)) &&
                  (C.all fun w => !x.graph.adjBool (X.getD i 0) w || decide (pi = pC))).length := by
                rw [← List.toFinset_card_of_nodup (List.nodup_range.filter _)]
                refine Finset.card_le_card_of_injOn (fun v => X.idxOf v.1) ?_ ?_
                · intro v hv
                  have hf := Finset.mem_filter.mp hv
                  have hi : X.idxOf v.1 < X.length := List.idxOf_lt_length_of_mem hf.2
                  have hget : X.getD (X.idxOf v.1) 0 = v.1 := by
                    rw [list_getD_eq_getElem _ _ _ hi, List.getElem_idxOf hi]
                  have hv_hap := mem_happyVertices.mp hf.1
                  have hcv : c' v = φ (partOf X.length code (X.idxOf v.1)) := by
                    have hsub : (⟨X.getD (X.idxOf v.1) 0, hXV _ (by
                      rw [list_getD_eq_getElem _ _ _ hi]; exact List.getElem_mem hi)⟩ :
                      {v // v ∈ x.graph.vertices}) = v := Subtype.ext hget
                    exact (congrArg c' hsub.symm).trans (hφ_at (X.idxOf v.1) hi).symm
                  refine Finset.mem_coe.mpr (List.mem_toFinset.mpr (List.mem_filter.mpr
                    ⟨List.mem_range.mpr hi, ?_⟩))
                  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range,
                    Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq]
                  refine ⟨fun j hj => ?_, fun w hw => ?_⟩
                  · by_cases ha : x.graph.adjBool (X.getD (X.idxOf v.1) 0) (X.getD j 0) = true
                    · right
                      have hjX := hXV (X.getD j 0)
                        (by rw [list_getD_eq_getElem _ _ _ hj]; exact List.getElem_mem hj)
                      have hce := hv_hap ⟨X.getD j 0, hjX⟩ (Graph.induced_adj.mpr
                        ((x.graph.adjBool_eq_true_iff _ _).mp (hget ▸ ha)))
                      have hsub : (⟨X.getD (X.idxOf v.1) 0, hXV _ (by
                        rw [list_getD_eq_getElem _ _ _ hi]; exact List.getElem_mem hi)⟩ :
                        {v // v ∈ x.graph.vertices}) = v := Subtype.ext hget
                      exact (hcode_c j hj (X.idxOf v.1) hi).mpr (by rw [hsub]; exact hce)
                    · exact Or.inl (Bool.eq_false_iff.mpr ha)
                  · by_cases ha : x.graph.adjBool (X.getD (X.idxOf v.1) 0) w = true
                    · right
                      have hce := hv_hap ⟨w, hCV w hw⟩ (Graph.induced_adj.mpr
                        ((x.graph.adjBool_eq_true_iff _ _).mp (hget ▸ ha)))
                      have hφa : φ (partOf X.length code (X.idxOf v.1)) = aFin :=
                        hcv.symm.trans (hce.symm.trans (Fin.ext (hc'_C ⟨w, hCV w hw⟩ hw)))
                      exact (hφ_eq_a _ ((mem_activeParts_iff hd).mpr ⟨_, hi, rfl⟩)).mp hφa
                    · exact Or.inl (Bool.eq_false_iff.mpr ha)
                · intro v₁ h₁ v₂ h₂ heq
                  have hv1 := (Finset.mem_filter.mp h₁).2
                  have hv2 := (Finset.mem_filter.mp h₂).2
                  have hi1 := List.idxOf_lt_length_of_mem hv1
                  have hi2 := List.idxOf_lt_length_of_mem hv2
                  have h1' : X[X.idxOf v₁.1]'hi1 = v₁.1 := List.getElem_idxOf hi1
                  have h2' : X[X.idxOf v₂.1]'hi2 = v₂.1 := List.getElem_idxOf hi2
                  exact Subtype.ext (by rw [← h1', ← h2']; simp only [heq])
              have hHC_le : HC.card ≤ (C.filter fun w =>
                  (List.range X.length).all fun i =>
                    !x.graph.adjBool w (X.getD i 0) ||
                    decide (partOf X.length code i = pC)).length := by
                rw [← List.toFinset_card_of_nodup (hC_nodup.filter _)]
                refine Finset.card_le_card_of_injOn Subtype.val ?_ (fun _ _ _ _ h => Subtype.ext h)
                intro v hv
                have hf := Finset.mem_filter.mp hv
                have hv_hap := mem_happyVertices.mp hf.1
                refine Finset.mem_coe.mpr (List.mem_toFinset.mpr (List.mem_filter.mpr ⟨hf.2, ?_⟩))
                simp only [List.all_eq_true, List.mem_range, Bool.or_eq_true,
                  Bool.not_eq_true', decide_eq_true_eq]
                intro i hi
                by_cases ha : x.graph.adjBool v.1 (X.getD i 0) = true
                · right
                  have hiX := hXV (X.getD i 0)
                    (by rw [list_getD_eq_getElem _ _ _ hi]; exact List.getElem_mem hi)
                  have hce := hv_hap ⟨X.getD i 0, hiX⟩
                    (Graph.induced_adj.mpr ((x.graph.adjBool_eq_true_iff _ _).mp ha))
                  have hφa : φ (partOf X.length code i) = aFin :=
                    (hφ_at i hi).trans (hce.trans (Fin.ext (hc'_C v hf.2)))
                  exact (hφ_eq_a _ ((mem_activeParts_iff hd).mpr ⟨i, hi, rfl⟩)).mp hφa
                · exact Or.inl (Bool.eq_false_iff.mpr ha)
              have hcard_le : happyVertexCount x.graph.induced c' ≤ HX.card + HC.card := by
                rw [← card_happyVertices]
                exact (Finset.card_le_card hH_sub).trans (Finset.card_union_le _ _)
              unfold mhvCliqueScoreB
              dsimp only at hHX_le ⊢
              omega
            · -- Case A completeness.
              left
              push Not at hChap
              exact mhvCliqueTryA_complete_of_no_clique_happy hd hvp hXV hCV hmemC_of_notX hBge
                c hext hcnt hChap

private theorem tryMHVClique_complete (x : HappyColoringInstance) :
    ∃ B ≤ max (2 ^ cliqueModulatorNum x.graph)
      (cliqueModulatorNum x.graph ^ cliqueModulatorNum x.graph *
        2 ^ cliqueModulatorNum x.graph),
      (tryMHVClique (x, B)).isSome = true := by
  set d := cliqueModulatorNum x.graph
  set B := max (2 ^ d) (d ^ d * 2 ^ d)
  refine ⟨B, le_rfl, ?_⟩
  unfold tryMHVClique
  dsimp only
  cases hvp : validPrecolors x with
  | false => simp
  | true =>
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    obtain ⟨X, hX, hXlen⟩ :=
      findVertexCoverInBudget_complete (G := x.graph.compl) (B := B) (le_max_left _ _)
    rw [hX]
    dsimp only
    by_cases hd0 : X.length = 0
    · simp [hd0]
    · have hpow1 : X.length ^ X.length ≤ d ^ d := by
        have hd_pos : 0 < d := lt_of_lt_of_le (Nat.pos_of_ne_zero hd0) hXlen
        calc X.length ^ X.length ≤ d ^ X.length := Nat.pow_le_pow_left hXlen _
          _ ≤ d ^ d := Nat.pow_le_pow_right hd_pos hXlen
      have hpow2 : 2 ^ X.length ≤ 2 ^ d := Nat.pow_le_pow_right (by norm_num) hXlen
      have hprod : X.length ^ X.length * 2 ^ X.length ≤ d ^ d * 2 ^ d :=
        Nat.mul_le_mul hpow1 hpow2
      have hnotlt : ¬ B < X.length ^ X.length * 2 ^ X.length := by
        have : d ^ d * 2 ^ d ≤ B := le_max_right _ _
        omega
      simp [hd0, hnotlt]

/-! ### 3. Polynomial-time computability of `tryMHVClique` -/

private theorem computableInPolyTime_mhvCliqueValidB :
    ComputableInPolyTime
      (fun q : (((HappyColoringInstance × List ℕ) × ℕ) × ℕ) × ℕ =>
        mhvCliqueValidB q.1.1.1.1 q.1.1.1.2 q.1.1.2 q.1.2 q.2)
      (encPair (encPair (encPair (encPair encHappyColoringInstance (encList encNat)) encNat)
        encNat) encUnary) encBool := by
  unfold mhvCliqueValidB
  let encQ := encPair (encPair (encPair (encPair encHappyColoringInstance (encList encNat))
    encNat) encNat) encUnary
  have hx : ComputableInPolyTime
      (fun q : (((HappyColoringInstance × List ℕ) × ℕ) × ℕ) × ℕ => q.1.1.1.1)
      encQ encHappyColoringInstance :=
    (ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.fst _ _).comp
      ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)))
  have hX : ComputableInPolyTime
      (fun q : (((HappyColoringInstance × List ℕ) × ℕ) × ℕ) × ℕ => q.1.1.1.2)
      encQ (encList encNat) :=
    (ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.fst _ _).comp
      ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)))
  have ha : ComputableInPolyTime
      (fun q : (((HappyColoringInstance × List ℕ) × ℕ) × ℕ) × ℕ => q.1.1.2) encQ encNat :=
    (ComputableInPolyTime.snd _ _).comp
      ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _))
  have hcode : ComputableInPolyTime
      (fun q : (((HappyColoringInstance × List ℕ) × ℕ) × ℕ) × ℕ => q.1.2) encQ encNat :=
    (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)
  have hpC : ComputableInPolyTime
      (fun q : (((HappyColoringInstance × List ℕ) × ℕ) × ℕ) × ℕ => q.2) encQ encUnary :=
    ComputableInPolyTime.snd _ _
  have hdU := (ComputableInPolyTime.length_list encNat).comp hX
  have hparts := computableInPolyTime_activeParts.comp (hdU.prod hcode)
  have hmhe := (computableInPolyTime_mheCodeValid.comp ((hx.prod hX).prod hcode)).of_enc_eq
    fun _ => rfl
  have hcond := ComputableInPolyTime.decide_eq' hpC hdU
  have hthen : ComputableInPolyTime
      (fun q : (((HappyColoringInstance × List ℕ) × ℕ) × ℕ) × ℕ =>
        decide ((activeParts q.1.1.1.2.length q.1.2).length + 1 ≤ q.1.1.1.1.numColors) &&
        (activeParts q.1.1.1.2.length q.1.2).all fun p =>
          decide (mheForced q.1.1.1.1 q.1.1.1.2 q.1.2 p ≠ some q.1.1.2)) encQ encBool := by
    have h1 := ComputableInPolyTime.binary_le.comp
      ((ComputableInPolyTime.binary_add'
        (ComputableInPolyTime.unary_to_binary.comp
          ((ComputableInPolyTime.length_list encUnary).comp hparts))
        (ComputableInPolyTime.const 1)).prod (computableInPolyTime_numColors.comp hx))
    have h2 : ComputableInPolyTime
        (fun q : (((HappyColoringInstance × List ℕ) × ℕ) × ℕ) × ℕ =>
          (activeParts q.1.1.1.2.length q.1.2).all fun p =>
            decide (mheForced q.1.1.1.1 q.1.1.1.2 q.1.2 p ≠ some q.1.1.2)) encQ encBool := by
      refine ComputableInPolyTime.allWithInput hparts ?_
      let encR := encPair encQ encUnary
      have hq : ComputableInPolyTime
          (fun r : ((((HappyColoringInstance × List ℕ) × ℕ) × ℕ) × ℕ) × ℕ => r.1) encR encQ :=
        ComputableInPolyTime.fst _ _
      have hp : ComputableInPolyTime
          (fun r : ((((HappyColoringInstance × List ℕ) × ℕ) × ℕ) × ℕ) × ℕ => r.2) encR encUnary :=
        ComputableInPolyTime.snd _ _
      have hforc := (computableInPolyTime_mheForced.comp
        ((((hx.comp hq).prod (hX.comp hq)).prod (hcode.comp hq)).prod hp)).of_enc_eq fun _ => rfl
      exact (ComputableInPolyTime.bool_not.comp
        (ComputableInPolyTime.decide_eq' hforc
          ((ComputableInPolyTime.optionSome _).comp (ha.comp hq)))).of_enc_eq fun _ => by simp
    exact ComputableInPolyTime.bool_and' h1 h2
  have helse : ComputableInPolyTime
      (fun q : (((HappyColoringInstance × List ℕ) × ℕ) × ℕ) × ℕ =>
        (activeParts q.1.1.1.2.length q.1.2).any (fun p => decide (p = q.2)) &&
        (!(mheForced q.1.1.1.1 q.1.1.1.2 q.1.2 q.2).isSome ||
          decide (mheForced q.1.1.1.1 q.1.1.1.2 q.1.2 q.2 = some q.1.1.2)) &&
        (activeParts q.1.1.1.2.length q.1.2).all fun p =>
          decide (p = q.2) || decide (mheForced q.1.1.1.1 q.1.1.1.2 q.1.2 p ≠ some q.1.1.2))
      encQ encBool := by
    have h1 : ComputableInPolyTime
        (fun q : (((HappyColoringInstance × List ℕ) × ℕ) × ℕ) × ℕ =>
          (activeParts q.1.1.1.2.length q.1.2).any fun p => decide (p = q.2)) encQ encBool := by
      refine ComputableInPolyTime.anyWithInput hparts ?_
      exact ComputableInPolyTime.decide_eq' (ComputableInPolyTime.snd _ _)
        (hpC.comp (ComputableInPolyTime.fst _ _))
    have hforcP := (computableInPolyTime_mheForced.comp
      (((hx.prod hX).prod hcode).prod hpC)).of_enc_eq fun _ => rfl
    have h2 := ComputableInPolyTime.bool_or'
      (ComputableInPolyTime.bool_not.comp
        (ComputableInPolyTime.optionIsSome (encB := encNat) hforcP))
      (ComputableInPolyTime.decide_eq' hforcP ((ComputableInPolyTime.optionSome _).comp ha))
    have h3 : ComputableInPolyTime
        (fun q : (((HappyColoringInstance × List ℕ) × ℕ) × ℕ) × ℕ =>
          (activeParts q.1.1.1.2.length q.1.2).all fun p =>
            decide (p = q.2) ||
            decide (mheForced q.1.1.1.1 q.1.1.1.2 q.1.2 p ≠ some q.1.1.2)) encQ encBool := by
      refine ComputableInPolyTime.allWithInput hparts ?_
      let encR := encPair encQ encUnary
      have hq : ComputableInPolyTime
          (fun r : ((((HappyColoringInstance × List ℕ) × ℕ) × ℕ) × ℕ) × ℕ => r.1) encR encQ :=
        ComputableInPolyTime.fst _ _
      have hp : ComputableInPolyTime
          (fun r : ((((HappyColoringInstance × List ℕ) × ℕ) × ℕ) × ℕ) × ℕ => r.2) encR encUnary :=
        ComputableInPolyTime.snd _ _
      have hforc := (computableInPolyTime_mheForced.comp
        ((((hx.comp hq).prod (hX.comp hq)).prod (hcode.comp hq)).prod hp)).of_enc_eq fun _ => rfl
      exact ComputableInPolyTime.bool_or' (ComputableInPolyTime.decide_eq' hp (hpC.comp hq))
        ((ComputableInPolyTime.bool_not.comp
          (ComputableInPolyTime.decide_eq' hforc
            ((ComputableInPolyTime.optionSome _).comp (ha.comp hq)))).of_enc_eq fun _ => by simp)
    exact ComputableInPolyTime.bool_and' (ComputableInPolyTime.bool_and' h1 h2) h3
  exact (ComputableInPolyTime.bool_and' hmhe
    (ComputableInPolyTime.ite hcond hthen helse)).of_enc_eq fun _ => rfl

private theorem computableInPolyTime_mhvCliqueScoreB :
    ComputableInPolyTime
      (fun q : (((Graph × List ℕ) × List ℕ) × ℕ) × ℕ =>
        mhvCliqueScoreB q.1.1.1.1 q.1.1.1.2 q.1.1.2 q.1.2 q.2)
      (encPair (encPair (encPair (encPair encGraph (encList encNat)) (encList encNat)) encNat)
        encUnary) encNat := by
  unfold mhvCliqueScoreB
  let encQ := encPair (encPair (encPair (encPair encGraph (encList encNat)) (encList encNat))
    encNat) encUnary
  have hG : ComputableInPolyTime
      (fun q : (((Graph × List ℕ) × List ℕ) × ℕ) × ℕ => q.1.1.1.1) encQ encGraph :=
    (ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.fst _ _).comp
      ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)))
  have hX : ComputableInPolyTime
      (fun q : (((Graph × List ℕ) × List ℕ) × ℕ) × ℕ => q.1.1.1.2) encQ (encList encNat) :=
    (ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.fst _ _).comp
      ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)))
  have hC : ComputableInPolyTime
      (fun q : (((Graph × List ℕ) × List ℕ) × ℕ) × ℕ => q.1.1.2) encQ (encList encNat) :=
    (ComputableInPolyTime.snd _ _).comp
      ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _))
  have hcode : ComputableInPolyTime
      (fun q : (((Graph × List ℕ) × List ℕ) × ℕ) × ℕ => q.1.2) encQ encNat :=
    (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)
  have hpC : ComputableInPolyTime
      (fun q : (((Graph × List ℕ) × List ℕ) × ℕ) × ℕ => q.2) encQ encUnary :=
    ComputableInPolyTime.snd _ _
  have hdU := (ComputableInPolyTime.length_list encNat).comp hX
  have hrng := ComputableInPolyTime.range.comp hdU
  have hscoreX : ComputableInPolyTime
      (fun q : (((Graph × List ℕ) × List ℕ) × ℕ) × ℕ =>
        ((List.range q.1.1.1.2.length).filter fun i =>
          ((List.range q.1.1.1.2.length).all fun j =>
            !q.1.1.1.1.adjBool (q.1.1.1.2.getD i 0) (q.1.1.1.2.getD j 0) ||
            decide (partOf q.1.1.1.2.length q.1.2 j = partOf q.1.1.1.2.length q.1.2 i)) &&
          (q.1.1.2.all fun w =>
            !q.1.1.1.1.adjBool (q.1.1.1.2.getD i 0) w ||
            decide (partOf q.1.1.1.2.length q.1.2 i = q.2))).length) encQ encNat := by
    refine ComputableInPolyTime.unary_to_binary.comp
      ((ComputableInPolyTime.length_list encUnary).comp
        (ComputableInPolyTime.filterWithInput hrng ?_))
    have ha1 : ComputableInPolyTime
        (fun r : ((((Graph × List ℕ) × List ℕ) × ℕ) × ℕ) × ℕ =>
          (List.range r.1.1.1.1.2.length).all fun j =>
            !r.1.1.1.1.1.adjBool (r.1.1.1.1.2.getD r.2 0) (r.1.1.1.1.2.getD j 0) ||
            decide (partOf r.1.1.1.1.2.length r.1.1.2 j = partOf r.1.1.1.1.2.length r.1.1.2 r.2))
        (encPair encQ encUnary) encBool := by
      refine ComputableInPolyTime.allWithInput (hrng.comp (ComputableInPolyTime.fst _ _)) ?_
      let encS := encPair (encPair encQ encUnary) encUnary
      have hq : ComputableInPolyTime
          (fun s : (((((Graph × List ℕ) × List ℕ) × ℕ) × ℕ) × ℕ) × ℕ => s.1.1) encS encQ :=
        (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)
      have hiU : ComputableInPolyTime
          (fun s : (((((Graph × List ℕ) × List ℕ) × ℕ) × ℕ) × ℕ) × ℕ => s.1.2) encS encUnary :=
        (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)
      have hjU : ComputableInPolyTime
          (fun s : (((((Graph × List ℕ) × List ℕ) × ℕ) × ℕ) × ℕ) × ℕ => s.2) encS encUnary :=
        ComputableInPolyTime.snd _ _
      have hXi := ComputableInPolyTime.listGetD_binary (encA := encNat) 0 (hX.comp hq)
        (ComputableInPolyTime.unary_to_binary.comp hiU)
      have hXj := ComputableInPolyTime.listGetD_binary (encA := encNat) 0 (hX.comp hq)
        (ComputableInPolyTime.unary_to_binary.comp hjU)
      have hadj := Graph.computableInPolyTime_adjBool_comp (hG.comp hq) hXi hXj
      have hpi := computableInPolyTime_partOf.comp (((hdU.comp hq).prod (hcode.comp hq)).prod hiU)
      have hpj := computableInPolyTime_partOf.comp (((hdU.comp hq).prod (hcode.comp hq)).prod hjU)
      exact ComputableInPolyTime.bool_or' (ComputableInPolyTime.bool_not.comp hadj)
        (ComputableInPolyTime.decide_eq' hpj hpi)
    have ha2 : ComputableInPolyTime
        (fun r : ((((Graph × List ℕ) × List ℕ) × ℕ) × ℕ) × ℕ =>
          r.1.1.1.2.all fun w =>
            !r.1.1.1.1.1.adjBool (r.1.1.1.1.2.getD r.2 0) w ||
            decide (partOf r.1.1.1.1.2.length r.1.1.2 r.2 = r.1.2))
        (encPair encQ encUnary) encBool := by
      refine ComputableInPolyTime.allWithInput (hC.comp (ComputableInPolyTime.fst _ _)) ?_
      let encS := encPair (encPair encQ encUnary) encNat
      have hq : ComputableInPolyTime
          (fun s : (((((Graph × List ℕ) × List ℕ) × ℕ) × ℕ) × ℕ) × ℕ => s.1.1) encS encQ :=
        (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)
      have hiU : ComputableInPolyTime
          (fun s : (((((Graph × List ℕ) × List ℕ) × ℕ) × ℕ) × ℕ) × ℕ => s.1.2) encS encUnary :=
        (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)
      have hw : ComputableInPolyTime
          (fun s : (((((Graph × List ℕ) × List ℕ) × ℕ) × ℕ) × ℕ) × ℕ => s.2) encS encNat :=
        ComputableInPolyTime.snd _ _
      have hXi := ComputableInPolyTime.listGetD_binary (encA := encNat) 0 (hX.comp hq)
        (ComputableInPolyTime.unary_to_binary.comp hiU)
      have hadj := Graph.computableInPolyTime_adjBool_comp (hG.comp hq) hXi hw
      have hpi := computableInPolyTime_partOf.comp (((hdU.comp hq).prod (hcode.comp hq)).prod hiU)
      exact ComputableInPolyTime.bool_or' (ComputableInPolyTime.bool_not.comp hadj)
        (ComputableInPolyTime.decide_eq' hpi
          (ComputableInPolyTime.unary_to_binary.comp (hpC.comp hq)))
    exact ComputableInPolyTime.bool_and' ha1 ha2
  have hscoreC : ComputableInPolyTime
      (fun q : (((Graph × List ℕ) × List ℕ) × ℕ) × ℕ =>
        (q.1.1.2.filter fun w =>
          (List.range q.1.1.1.2.length).all fun i =>
            !q.1.1.1.1.adjBool w (q.1.1.1.2.getD i 0) ||
            decide (partOf q.1.1.1.2.length q.1.2 i = q.2)).length) encQ encNat := by
    refine ComputableInPolyTime.unary_to_binary.comp
      ((ComputableInPolyTime.length_list encNat).comp (ComputableInPolyTime.filterWithInput hC ?_))
    refine ComputableInPolyTime.allWithInput (hrng.comp (ComputableInPolyTime.fst _ _)) ?_
    let encS := encPair (encPair encQ encNat) encUnary
    have hq : ComputableInPolyTime
        (fun s : (((((Graph × List ℕ) × List ℕ) × ℕ) × ℕ) × ℕ) × ℕ => s.1.1) encS encQ :=
      (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)
    have hw : ComputableInPolyTime
        (fun s : (((((Graph × List ℕ) × List ℕ) × ℕ) × ℕ) × ℕ) × ℕ => s.1.2) encS encNat :=
      (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)
    have hiU : ComputableInPolyTime
        (fun s : (((((Graph × List ℕ) × List ℕ) × ℕ) × ℕ) × ℕ) × ℕ => s.2) encS encUnary :=
      ComputableInPolyTime.snd _ _
    have hXi := ComputableInPolyTime.listGetD_binary (encA := encNat) 0 (hX.comp hq)
      (ComputableInPolyTime.unary_to_binary.comp hiU)
    have hadj := Graph.computableInPolyTime_adjBool_comp (hG.comp hq) hw hXi
    have hpi := computableInPolyTime_partOf.comp (((hdU.comp hq).prod (hcode.comp hq)).prod hiU)
    exact ComputableInPolyTime.bool_or' (ComputableInPolyTime.bool_not.comp hadj)
      (ComputableInPolyTime.decide_eq' hpi
        (ComputableInPolyTime.unary_to_binary.comp (hpC.comp hq)))
  exact (ComputableInPolyTime.binary_add' hscoreX hscoreC).of_enc_eq fun _ => rfl

private theorem computableInPolyTime_tryMHVClique :
    ComputableInPolyTime tryMHVClique (encPair encHappyColoringInstance encUnary)
      (encOption encBool) := by
  unfold tryMHVClique
  let encP := encPair encHappyColoringInstance encUnary
  have hx : ComputableInPolyTime (fun p : HappyColoringInstance × ℕ => p.1)
      encP encHappyColoringInstance := ComputableInPolyTime.fst _ _
  have hB : ComputableInPolyTime (fun p : HappyColoringInstance × ℕ => p.2)
      encP encUnary := ComputableInPolyTime.snd _ _
  have hvp := computableInPolyTime_validPrecolors.comp hx
  have hvc : ComputableInPolyTime
      (fun p : HappyColoringInstance × ℕ => findVertexCoverInBudget p.1.graph.compl p.2)
      encP (encOption (encList encNat)) :=
    computableInPolyTime_findVertexCoverInBudget.comp
      ((Graph.computableInPolyTime_compl.comp (computableInPolyTime_graph.comp hx)).prod hB)
  refine ComputableInPolyTime.ite (ComputableInPolyTime.bool_not.comp hvp)
    (ComputableInPolyTime.const (some false)) ?_
  have hbranch : ComputableInPolyTime
      (fun q : (HappyColoringInstance × ℕ) × List ℕ =>
        let x := q.1.1
        let B := q.1.2
        let X := q.2
        let d := X.length
        let V := x.graph.distinctVertices
        if decide (d = 0) then
          some (decide (x.target = 0) ||
            (decide (x.target ≤ V.length) && decide ((precolorUsedColors x).length ≤ 1)))
        else if decide (B < d ^ d * 2 ^ d) then none
        else
          let C := V.filter fun w => !(X.any fun u => decide (u = w))
          let okA := mhvCliqueTryA x X C B
          let okB := (candidateColors x).any fun a =>
            (C.all fun w => !(x.precolorAt w).isSome || decide (x.precolorAt w = some a)) &&
            (List.range (min B (d ^ d))).any fun code =>
              (List.range (d + 1)).any fun pC =>
                mhvCliqueValidB x X a code pC &&
                decide (x.target ≤ mhvCliqueScoreB x.graph X C code pC)
          some (okA || okB))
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
    have hd0 := ComputableInPolyTime.decide_eq' hdB (ComputableInPolyTime.const 0)
    have hbr0 : ComputableInPolyTime
        (fun q : (HappyColoringInstance × ℕ) × List ℕ =>
          decide (q.1.1.target = 0) ||
          (decide (q.1.1.target ≤ q.1.1.graph.distinctVertices.length) &&
            decide ((precolorUsedColors q.1.1).length ≤ 1))) encQ encBool :=
      ComputableInPolyTime.bool_or'
        (ComputableInPolyTime.decide_eq' (computableInPolyTime_target.comp hx')
          (ComputableInPolyTime.const 0))
        (ComputableInPolyTime.bool_and'
          (ComputableInPolyTime.binary_le.comp
            ((computableInPolyTime_target.comp hx').prod
              (ComputableInPolyTime.unary_to_binary.comp
                ((ComputableInPolyTime.length_list encNat).comp hV))))
          (ComputableInPolyTime.binary_le.comp
            ((ComputableInPolyTime.unary_to_binary.comp
              ((ComputableInPolyTime.length_list encNat).comp
                (computableInPolyTime_precolorUsedColors.comp hx'))).prod
              (ComputableInPolyTime.const 1))))
    have hpow2 := ComputableInPolyTime.binary_two_pow.comp hdU
    have hdd := ComputableInPolyTime.binary_pow' hdB hdU
    have hdd2 := ComputableInPolyTime.binary_mul.comp (hdd.prod hpow2)
    have hBlt := ComputableInPolyTime.binary_lt.comp
      ((ComputableInPolyTime.unary_to_binary.comp hB').prod hdd2)
    refine ComputableInPolyTime.ite hd0 ((ComputableInPolyTime.optionSome _).comp hbr0)
      (ComputableInPolyTime.ite hBlt (ComputableInPolyTime.const none) ?_)
    have hC : ComputableInPolyTime
        (fun q : (HappyColoringInstance × ℕ) × List ℕ =>
          q.1.1.graph.distinctVertices.filter fun w => !(q.2.any fun u => decide (u = w)))
        encQ (encList encNat) := by
      refine ComputableInPolyTime.filterWithInput hV ?_
      refine ComputableInPolyTime.bool_not.comp
        (ComputableInPolyTime.anyWithInput (hX'.comp (ComputableInPolyTime.fst _ _)) ?_)
      exact ComputableInPolyTime.decide_eq' (ComputableInPolyTime.snd _ _)
        ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _))
    have hokA := (computableInPolyTime_mhvCliqueTryA.comp
      (((hx'.prod hX').prod hC).prod hB')).of_enc_eq fun _ => rfl
    have hrngB : ComputableInPolyTime
        (fun q : (HappyColoringInstance × ℕ) × List ℕ =>
          List.range (min q.1.2 (q.2.length ^ q.2.length))) encQ (encList encNat) :=
      ((ComputableInPolyTime.map ComputableInPolyTime.unary_to_binary).comp
        (ComputableInPolyTime.range.comp
          (ComputableInPolyTime.binary_min_unary' hB' hdd))).of_enc_eq fun _ => by simp
    have hrngPC := ComputableInPolyTime.range.comp (ComputableInPolyTime.unary_succ.comp hdU)
    have hokB : ComputableInPolyTime
        (fun q : (HappyColoringInstance × ℕ) × List ℕ =>
          (candidateColors q.1.1).any fun a =>
            ((q.1.1.graph.distinctVertices.filter fun w => !(q.2.any fun u => decide (u = w))).all
              fun w => !(q.1.1.precolorAt w).isSome || decide (q.1.1.precolorAt w = some a)) &&
            (List.range (min q.1.2 (q.2.length ^ q.2.length))).any fun code =>
              (List.range (q.2.length + 1)).any fun pC =>
                mhvCliqueValidB q.1.1 q.2 a code pC &&
                decide (q.1.1.target ≤ mhvCliqueScoreB q.1.1.graph q.2
                  (q.1.1.graph.distinctVertices.filter fun w => !(q.2.any fun u => decide (u = w)))
                  code pC)) encQ encBool := by
      refine ComputableInPolyTime.anyWithInput (computableInPolyTime_candidateColors.comp hx') ?_
      let encR := encPair encQ encNat
      have hq : ComputableInPolyTime
          (fun r : ((HappyColoringInstance × ℕ) × List ℕ) × ℕ => r.1) encR encQ :=
        ComputableInPolyTime.fst _ _
      have ha : ComputableInPolyTime
          (fun r : ((HappyColoringInstance × ℕ) × List ℕ) × ℕ => r.2) encR encNat :=
        ComputableInPolyTime.snd _ _
      have hCok : ComputableInPolyTime
          (fun r : ((HappyColoringInstance × ℕ) × List ℕ) × ℕ =>
            (r.1.1.1.graph.distinctVertices.filter fun w =>
                !(r.1.2.any fun u => decide (u = w))).all
              fun w =>
                !(r.1.1.1.precolorAt w).isSome || decide (r.1.1.1.precolorAt w = some r.2))
          encR encBool := by
        refine ComputableInPolyTime.allWithInput (hC.comp hq) ?_
        have hpc := computableInPolyTime_precolorAt.comp
          ((hx'.comp (hq.comp (ComputableInPolyTime.fst _ _))).prod (ComputableInPolyTime.snd _ _))
        exact ComputableInPolyTime.bool_or'
          (ComputableInPolyTime.bool_not.comp
            (ComputableInPolyTime.optionIsSome (encB := encNat) hpc))
          (ComputableInPolyTime.decide_eq' hpc
            ((ComputableInPolyTime.optionSome _).comp (ha.comp (ComputableInPolyTime.fst _ _))))
      have hanyCode : ComputableInPolyTime
          (fun r : ((HappyColoringInstance × ℕ) × List ℕ) × ℕ =>
            (List.range (min r.1.1.2 (r.1.2.length ^ r.1.2.length))).any fun code =>
              (List.range (r.1.2.length + 1)).any fun pC =>
                mhvCliqueValidB r.1.1.1 r.1.2 r.2 code pC &&
                decide (r.1.1.1.target ≤ mhvCliqueScoreB r.1.1.1.graph r.1.2
                  (r.1.1.1.graph.distinctVertices.filter fun w =>
                    !(r.1.2.any fun u => decide (u = w))) code pC)) encR encBool := by
        refine ComputableInPolyTime.anyWithInput (hrngB.comp hq) ?_
        refine ComputableInPolyTime.anyWithInput
          (hrngPC.comp (hq.comp (ComputableInPolyTime.fst _ _))) ?_
        let encT := encPair (encPair encR encNat) encUnary
        have hr : ComputableInPolyTime
            (fun t : ((((HappyColoringInstance × ℕ) × List ℕ) × ℕ) × ℕ) × ℕ => t.1.1) encT encR :=
          (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)
        have hcode : ComputableInPolyTime
            (fun t : ((((HappyColoringInstance × ℕ) × List ℕ) × ℕ) × ℕ) × ℕ => t.1.2)
            encT encNat := (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)
        have hpC : ComputableInPolyTime
            (fun t : ((((HappyColoringInstance × ℕ) × List ℕ) × ℕ) × ℕ) × ℕ => t.2)
            encT encUnary := ComputableInPolyTime.snd _ _
        have hqt := hq.comp hr
        have hvalB := (computableInPolyTime_mhvCliqueValidB.comp
          (((((hx'.comp hqt).prod (hX'.comp hqt)).prod (ha.comp hr)).prod hcode).prod
            hpC)).of_enc_eq fun _ => rfl
        have hscB := (computableInPolyTime_mhvCliqueScoreB.comp
          (((((computableInPolyTime_graph.comp (hx'.comp hqt)).prod (hX'.comp hqt)).prod
            (hC.comp hqt)).prod hcode).prod hpC)).of_enc_eq fun _ => rfl
        exact ComputableInPolyTime.bool_and' hvalB
          (ComputableInPolyTime.binary_le.comp
            ((computableInPolyTime_target.comp (hx'.comp hqt)).prod hscB))
      exact ComputableInPolyTime.bool_and' hCok hanyCode
    exact ((ComputableInPolyTime.optionSome _).comp
      (ComputableInPolyTime.bool_or' hokA hokB)).of_enc_eq fun _ => rfl
  exact (ComputableInPolyTime.optionElimWithInput hvc (ComputableInPolyTime.const none)
    hbranch).of_enc_eq fun p => by
      cases findVertexCoverInBudget p.1.graph.compl p.2 <;> rfl

/-- **Theorem 3 (`MHV` half, Misra–Reddy `arXiv:1708.03853`)**:
`MaxHappyVertices` is fixed-parameter tractable when parameterized by the clique modulator number
`cliqueModulatorNum x.graph` (with polynomial dependence on the number of colors `x.numColors`). -/
theorem maxHappyVertices_mem_FPT_cliqueModulator :
    MaxHappyVertices ∈ FPT encHappyColoringInstance fun x => cliqueModulatorNum x.graph :=
  mem_FPT_of_polyTime_unaryBudget (tryBudget := tryMHVClique)
    computableInPolyTime_tryMHVClique tryMHVClique_sound
    ⟨fun d => max (2 ^ d) (d ^ d * 2 ^ d), tryMHVClique_complete⟩

end

end Papers.arxiv_1708_03853
