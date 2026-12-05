module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cody D. Murray and R. Ryan Williams, "On the
   (Non) NP-Hardness of Computing Circuit Complexity", toc-v013a004, DOI:
   https://doi.org/10.4086/toc.2017.v013a004. Original paper copyright (c) the author(s), licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.toc_v013a004.Defs
import CslibFrontier.Computability.Circuit.Boolean.Unbounded.Encoding
import CslibFrontier.Computability.Circuit.Depth
import CslibFrontier.Computability.Circuit.Encoding.Basic
import CslibFrontier.Computability.Circuit.Program
import CslibFrontier.Computability.Circuit.WireNumber
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Finite
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeLoops

/-!
# Uniform Gate-Depth Computation for Unbounded Fan-in Circuits (Section 4.2)

Computes the exact depth of every gate in an encoded unbounded fan-in Boolean circuit in
deterministic polynomial time and proves agreement with `Cslib.Circuits.Program.depths`.

## Main definitions

* `Papers.«toc-v013a004».gateDepths`: gate depths of an encoded unbounded fan-in circuit.

## Main results

* `Papers.«toc-v013a004».gateDepths_getD_eq_depths`: `gateDepths` agrees with `C.program.depths`.
* `Papers.«toc-v013a004».gateDepths_wire_lt`: every wire read by a gate is strictly shallower.
* `Papers.«toc-v013a004».computableInPolyTime_gateDepths`: `gateDepths` runs in polynomial time.
-/

public section

namespace Papers.toc_v013a004

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Cslib.Complexity
open Turing Turing.MultiTapeTM

/-- One step of computing gate depths for an encoded circuit with `N` inputs. -/
@[expose] def gateDepthStep (N : ℕ) (ds : List ℕ) (g : Unbounded.Op × List ℕ) : List ℕ :=
  let wireDepth (w : ℕ) : ℕ := if w < N then 0 else ds.getD (w - N) 0
  let d_in := g.2.foldl (fun acc w => max acc (wireDepth w)) 0
  ds ++ [d_in + 1]

/-- Compute the list of gate depths for an encoded gate list with `N` inputs. -/
@[expose] def gateDepths (N : ℕ) (gates : List (Unbounded.Op × List ℕ)) : List ℕ :=
  gates.foldl (gateDepthStep N) []

private theorem length_foldl_gateDepthStep (N : ℕ) (gates : List (Unbounded.Op × List ℕ))
    (ds : List ℕ) : (gates.foldl (gateDepthStep N) ds).length = ds.length + gates.length := by
  induction gates generalizing ds with
  | nil => simp
  | cons g gs ih =>
    simp only [List.foldl_cons, ih, gateDepthStep, List.length_append, List.length_cons,
      List.length_nil]
    omega

theorem length_gateDepths (N : ℕ) (gates : List (Unbounded.Op × List ℕ)) :
    (gateDepths N gates).length = gates.length := by
  unfold gateDepths
  simpa using length_foldl_gateDepthStep N gates []

private theorem foldl_gateDepthStep_prefix (N : ℕ) (gates : List (Unbounded.Op × List ℕ))
    (ds : List ℕ) (i : ℕ) (hi : i < ds.length) :
    (gates.foldl (gateDepthStep N) ds).getD i 0 = ds.getD i 0 := by
  induction gates generalizing ds with
  | nil => rfl
  | cons g gs ih =>
    simp only [List.foldl_cons]
    have hi' : i < (gateDepthStep N ds g).length := by
      simp only [gateDepthStep, List.length_append, List.length_singleton]; omega
    rw [ih (gateDepthStep N ds g) hi']
    unfold gateDepthStep
    simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

private theorem foldl_max_list_eq_fin {α : Type*} (l : List α) (f : α → ℕ) (init : ℕ) :
    l.foldl (fun acc a => max acc (f a)) init =
      Fin.foldl l.length (fun acc i => max acc (f l[i.val])) init := by
  induction l generalizing init with
  | nil => simp
  | cons a ls ih =>
    simp only [List.foldl_cons, List.length_cons, Fin.foldl_succ]
    exact ih (max init (f a))

private theorem circuit_wire_lt {N m : ℕ} (C : Circuit Unbounded.signature N m)
    {k : ℕ} (hk : k < C.size) (a : Fin (Unbounded.signature.Arity (C.program.lines ⟨k, hk⟩).op)) :
    ((C.program.lines ⟨k, hk⟩).wires a).toNat < N + k := by
  have hsome : (Circuit.ofCode N m C.code : Option (Circuit Unbounded.signature N m)).isSome := by
    rw [Circuit.ofCode_code]; rfl
  have hcodeFrom : Program.IsCodeFrom Unbounded.signature N 0 C.code.1 :=
    (Circuit.isSome_ofCode_iff.1 hsome).1
  have hlen : C.code.1.length = C.size := Circuit.length_code_fst C
  have hline_eq : C.code.1[k]'(hlen.symm ▸ hk) = (C.program.lines ⟨k, hk⟩).code := by
    have h1 : C.program.code[k]? = some (C.program.lines ⟨k, hk⟩).code := by
      simp [Program.code_eq_ofFn_lines, hk]
    have h2 : C.code.1[k]? = some (C.code.1[k]'(hlen.symm ▸ hk)) :=
      List.getElem?_eq_getElem (hlen.symm ▸ hk)
    change C.program.code[k]? = _ at h2
    exact Option.some.inj (h2.symm.trans h1)
  have hmem : ((C.program.lines ⟨k, hk⟩).wires a).toNat ∈ (C.code.1[k]'(hlen.symm ▸ hk)).2 := by
    rw [hline_eq, Line.code]
    exact List.mem_ofFn.2 ⟨a, rfl⟩
  have hlt := (hcodeFrom.getElem k (hlen.symm ▸ hk)).2 _ hmem
  omega

/-- `gateDepths N C.code.1` agrees entry-by-entry with `C.program.depths`. -/
theorem gateDepths_getD_eq_depths {N m : ℕ} (C : Circuit Unbounded.signature N m)
    (k : ℕ) (hk : k < C.size) :
    (gateDepths N C.code.1).getD k 0 = C.program.depths ⟨k, hk⟩ := by
  have hcode_len : C.code.1.length = C.size := Circuit.length_code_fst C
  induction k using Nat.strongRecOn with
  | ind k ih =>
    have hk' : k < C.code.1.length := hcode_len.symm ▸ hk
    have hsplit : C.code.1 = C.code.1.take k ++ C.code.1[k]'hk' :: C.code.1.drop (k + 1) := by
      conv_lhs => rw [← List.take_append_drop k C.code.1]
      congr 1
      exact (List.cons_getElem_drop_succ (h := hk')).symm
    set pref := (C.code.1.take k).foldl (gateDepthStep N) []
    have hpref_len : pref.length = k := by
      rw [length_foldl_gateDepthStep]; simp [Nat.min_eq_left (Nat.le_of_lt hk')]
    have hpref_eq : ∀ j (hj : j < k), pref.getD j 0 = C.program.depths ⟨j, hj.trans hk⟩ := by
      intro j hj
      have hj_pref : j < pref.length := hpref_len.symm ▸ hj
      have h1 : (gateDepths N C.code.1).getD j 0 = pref.getD j 0 := by
        unfold gateDepths
        conv_lhs => rw [hsplit]
        rw [List.foldl_append]
        exact foldl_gateDepthStep_prefix N _ pref j hj_pref
      rw [← h1]
      exact ih j hj (hj.trans hk)
    have hget_k : (gateDepths N C.code.1).getD k 0 =
        (gateDepthStep N pref (C.code.1[k]'hk')).getD k 0 := by
      unfold gateDepths
      conv_lhs => rw [hsplit]
      rw [List.foldl_append, List.foldl_cons]
      have hk_step : k < (gateDepthStep N pref (C.code.1[k]'hk')).length := by
        simp only [gateDepthStep, List.length_append, List.length_singleton, hpref_len]; omega
      exact foldl_gateDepthStep_prefix N _ _ k hk_step
    rw [hget_k]
    have hstep_last : (gateDepthStep N pref (C.code.1[k]'hk')).getD k 0 =
        ((C.code.1[k]'hk').2.foldl
          (fun acc w => max acc (if w < N then 0 else pref.getD (w - N) 0)) 0) + 1 := by
      unfold gateDepthStep
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by rw [hpref_len])]
      simp [hpref_len]
    rw [hstep_last, Program.depths_eq_depth_lines, ← Line.depthWith_one, Line.depthWith]
    have hline_eq : C.code.1[k]'hk' = (C.program.lines ⟨k, hk⟩).code := by
      have h1 : C.program.code[k]? = some (C.program.lines ⟨k, hk⟩).code := by
        simp [Program.code_eq_ofFn_lines, hk]
      have h2 : C.code.1[k]? = some (C.code.1[k]'hk') := List.getElem?_eq_getElem hk'
      change C.program.code[k]? = _ at h2
      exact Option.some.inj (h2.symm.trans h1)
    rw [hline_eq]
    dsimp only [Line.code]
    rw [foldl_max_list_eq_fin]
    congr 1
    set line := C.program.lines ⟨k, hk⟩
    have hlen_fn : (List.ofFn fun j => (line.wires j).toNat).length =
        Unbounded.signature.Arity line.op := List.length_ofFn
    have hfold_eq : ∀ (m₁ m₂ : ℕ) (hm : m₁ = m₂) (f₁ : Fin m₁ → ℕ) (f₂ : Fin m₂ → ℕ) (init : ℕ),
        (∀ (i : ℕ) (h1 : i < m₁) (h2 : i < m₂), f₁ ⟨i, h1⟩ = f₂ ⟨i, h2⟩) →
        Fin.foldl m₁ (fun acc i => max acc (f₁ i)) init =
          Fin.foldl m₂ (fun acc i => max acc (f₂ i)) init := by
      intro m₁ m₂ hm
      subst hm
      intro f₁ f₂ init hf
      have : f₁ = f₂ := funext fun i => hf i.val i.isLt i.isLt
      rw [this]
    refine hfold_eq _ _ hlen_fn _ _ 0 fun idx h1 h2 => ?_
    simp only [List.getElem_ofFn]
    have hwlt := circuit_wire_lt C hk ⟨idx, h2⟩
    cases hw : line.wires ⟨idx, h2⟩ with
    | input i =>
      rw [Wire.toNat_input, ite_eq_left i.isLt]
      simp [Program.wireDepths]
    | gate j =>
      rw [Wire.toNat_gate]
      have hnotlt : ¬ N + j.val < N := by omega
      rw [ite_eq_right hnotlt]
      have hjlt : j.val < k := by
        change ((line.wires ⟨idx, h2⟩)).toNat < N + k at hwlt
        rw [hw, Wire.toNat_gate] at hwlt; omega
      have hsub : N + j.val - N = j.val := by omega
      rw [hsub, hpref_eq j.val hjlt]
      simp [Program.wireDepths]

/-- Every input wire of a gate of depth `d` has depth strictly less than `d`. -/
theorem gateDepths_wire_lt {N m : ℕ} (C : Circuit Unbounded.signature N m)
    {k : ℕ} (hk : k < C.size) {w : ℕ}
    (hw : w ∈ (C.code.1[k]'((Circuit.length_code_fst C).symm ▸ hk)).2) :
    (w < N ∧ 0 < (gateDepths N C.code.1).getD k 0) ∨
    (∃ k' < k, w = N + k' ∧
      (gateDepths N C.code.1).getD k' 0 < (gateDepths N C.code.1).getD k 0) := by
  have hcode_len : C.code.1.length = C.size := Circuit.length_code_fst C
  have hline_eq : C.code.1[k]'(hcode_len.symm ▸ hk) = (C.program.lines ⟨k, hk⟩).code := by
    have h1 : C.program.code[k]? = some (C.program.lines ⟨k, hk⟩).code := by
      simp [Program.code_eq_ofFn_lines, hk]
    have h2 : C.code.1[k]? = some (C.code.1[k]'(hcode_len.symm ▸ hk)) :=
      List.getElem?_eq_getElem (hcode_len.symm ▸ hk)
    change C.program.code[k]? = _ at h2
    exact Option.some.inj (h2.symm.trans h1)
  rw [hline_eq, Line.code] at hw
  simp only [List.mem_ofFn] at hw
  rcases hw with ⟨a, rfl⟩
  rw [gateDepths_getD_eq_depths C k hk]
  have hlt := Program.wireDepths_lines_lt C.program ⟨k, hk⟩ a
  have hwlt := circuit_wire_lt C hk a
  cases hwa : (C.program.lines ⟨k, hk⟩).wires a with
  | input i =>
    left
    refine ⟨by rw [Wire.toNat_input]; exact i.isLt, Program.depths_pos C.program ⟨k, hk⟩⟩
  | gate j =>
    right
    have hjlt : j.val < k := by rw [hwa, Wire.toNat_gate] at hwlt; omega
    refine ⟨j.val, hjlt, by rw [Wire.toNat_gate], ?_⟩
    rw [gateDepths_getD_eq_depths C j.val (hjlt.trans hk)]
    rw [hwa] at hlt
    simpa [Program.wireDepths] using hlt

private theorem gateDepthStep_max_le (N : ℕ) (ds : List ℕ) (g : Unbounded.Op × List ℕ)
    (B : ℕ) (hds : ∀ d ∈ ds, d ≤ B) :
    ∀ d ∈ gateDepthStep N ds g, d ≤ B + 1 := by
  intro d hd
  simp only [gateDepthStep, List.mem_append, List.mem_singleton] at hd
  rcases hd with h1 | rfl
  · exact (hds d h1).trans (Nat.le_succ B)
  · suffices hfold : ∀ (ws : List ℕ) (acc : ℕ), acc ≤ B →
        ws.foldl (fun a w => max a (if w < N then 0 else ds.getD (w - N) 0)) acc ≤ B by
      exact Nat.add_le_add_right (hfold g.2 0 (Nat.zero_le B)) 1
    intro ws
    induction ws with
    | nil => intro acc hacc; exact hacc
    | cons w ws ih =>
      intro acc hacc
      simp only [List.foldl_cons]
      refine ih _ (max_le hacc ?_)
      split_ifs
      · exact Nat.zero_le B
      · rw [List.getD_eq_getElem?_getD]
        cases hget : ds[w - N]? with
        | none => exact Nat.zero_le B
        | some v => exact hds v (List.mem_of_getElem? hget)

private def gateDepthMaxStep (p : ℕ × List ℕ) (acc w : ℕ) : ℕ :=
  max acc (if w < p.1 then 0 else p.2.getD (w - p.1) 0)

private theorem computableInPolyTime_gateDepthMaxStep :
    ComputableInPolyTime (fun r : ((ℕ × List ℕ) × ℕ) × ℕ => gateDepthMaxStep r.1.1 r.1.2 r.2)
      (encPair (encPair (encPair encNat (encList encNat)) encNat) encNat) encNat := by
  set encPar := encPair encNat (encList encNat)
  have hp := (ComputableInPolyTime.fst encPar encNat).comp
    (ComputableInPolyTime.fst (encPair encPar encNat) encNat)
  have hN' := (ComputableInPolyTime.fst encNat (encList encNat)).comp hp
  have hds' := (ComputableInPolyTime.snd encNat (encList encNat)).comp hp
  have hacc' := (ComputableInPolyTime.snd encPar encNat).comp
    (ComputableInPolyTime.fst (encPair encPar encNat) encNat)
  have hw' := ComputableInPolyTime.snd (encPair encPar encNat) encNat
  have hlt := ComputableInPolyTime.binary_lt' hw' hN'
  have hget := ComputableInPolyTime.listGetD_binary
    (encA := encNat) (encL := encList encNat) 0 hds' (ComputableInPolyTime.binary_sub' hw' hN')
  have hwd := hlt.ite (ComputableInPolyTime.const 0) hget
  have hcmp := ComputableInPolyTime.binary_le' hacc' hwd
  refine (hcmp.ite hwd hacc').of_enc_eq fun r => ?_
  unfold gateDepthMaxStep
  dsimp only [Function.comp_apply]
  simp only [decide_eq_true_eq]
  by_cases h : r.1.2 ≤ (if r.2 < r.1.1.1 then 0 else r.1.1.2.getD (r.2 - r.1.1.1) 0)
  · rw [ite_eq_left h, max_eq_right h]
  · rw [ite_eq_right h, max_eq_left (le_of_not_ge h)]

private def gateDepthFoldMax (p : ℕ × List ℕ) (ws : List ℕ) : ℕ :=
  ws.foldl (gateDepthMaxStep p) 0

private theorem computableInPolyTime_gateDepthFoldMax :
    ComputableInPolyTime (fun q : (ℕ × List ℕ) × List ℕ => gateDepthFoldMax q.1 q.2)
      (encPair (encPair encNat (encList encNat)) (encList encNat)) encNat := by
  unfold gateDepthFoldMax
  refine ComputableInPolyTime.foldlWith (encA := encNat) (encL := encList encNat)
    (encB := encNat) (encP := encPair encNat (encList encNat))
    (par := fun q : (ℕ × List ℕ) × List ℕ => q.1) (list := fun q => q.2) (init := fun _ => 0)
    (step := gateDepthMaxStep)
    (ComputableInPolyTime.fst (encPair encNat (encList encNat)) (encList encNat))
    (ComputableInPolyTime.snd (encPair encNat (encList encNat)) (encList encNat))
    (ComputableInPolyTime.const 0) computableInPolyTime_gateDepthMaxStep
    (B := fun q => (encPair (encPair encNat (encList encNat)) (encList encNat) q).length)
    .self fun q i _ => ?_
  have hle : ∀ (ws : List ℕ) (acc : ℕ),
      (encNat acc).length ≤
        (encPair (encPair encNat (encList encNat)) (encList encNat) q).length →
      (encNat (ws.foldl (gateDepthMaxStep q.1) acc)).length ≤
        (encPair (encPair encNat (encList encNat)) (encList encNat) q).length := by
    intro ws
    induction ws with
    | nil => intro acc hacc; exact hacc
    | cons w ws ih =>
      intro acc hacc
      simp only [List.foldl_cons]
      refine ih _ ?_
      unfold gateDepthMaxStep
      by_cases hcmp : acc ≤ (if w < q.1.1 then 0 else q.1.2.getD (w - q.1.1) 0)
      · rw [max_eq_right hcmp]
        split_ifs
        · simp [encNat_apply]
        · rw [List.getD_eq_getElem?_getD]
          cases hget : q.1.2[w - q.1.1]? with
          | none => simp [encNat_apply]
          | some v =>
            simp only [Option.getD_some]
            have h1 := length_le_encList_of_mem encNat (List.mem_of_getElem? hget)
            have h2 : (encList encNat q.1.2).length ≤
                (encPair (encPair encNat (encList encNat)) (encList encNat) q).length := by
              simp only [length_encPair]; omega
            omega
      · rw [max_eq_left (le_of_not_ge hcmp)]; exact hacc
  exact hle (q.2.take i) 0 (by simp [encNat_apply])

private theorem computableInPolyTime_gateDepthStep :
    ComputableInPolyTime
      (fun q : (ℕ × List ℕ) × (Unbounded.Op × List ℕ) => gateDepthStep q.1.1 q.1.2 q.2)
      (encPair (encPair encNat (encList encNat)) (encPair Unbounded.encOp (encList encNat)))
      (encList encNat) := by
  have hpar := ComputableInPolyTime.fst (encPair encNat (encList encNat))
    (encPair Unbounded.encOp (encList encNat))
  have hds := (ComputableInPolyTime.snd encNat (encList encNat)).comp hpar
  have hws := (ComputableInPolyTime.snd Unbounded.encOp (encList encNat)).comp
    (ComputableInPolyTime.snd (encPair encNat (encList encNat))
      (encPair Unbounded.encOp (encList encNat)))
  have hdin := computableInPolyTime_gateDepthFoldMax.comp (hpar.prod hws)
  have hnext := ComputableInPolyTime.binary_add' hdin (ComputableInPolyTime.const 1)
  exact ((ComputableInPolyTime.listAppend encNat).comp
    (hds.prod ((ComputableInPolyTime.cons encNat).comp
      (hnext.prod (ComputableInPolyTime.const []))))).of_enc_eq fun _ => rfl

/-- `gateDepths` is polynomial-time computable. -/
theorem computableInPolyTime_gateDepths :
    ComputableInPolyTime
      (fun p : ℕ × List (Unbounded.Op × List ℕ) => gateDepths p.1 p.2)
      (encPair encNat (encList (encPair Unbounded.encOp (encList encNat))))
      (encList encNat) := by
  unfold gateDepths
  set encG := encPair Unbounded.encOp (encList encNat)
  set encIn := encPair encNat (encList encG)
  refine ComputableInPolyTime.foldlWith (encA := encG) (encL := encList encG)
    (encB := encList encNat) (encP := encNat)
    (par := fun p => p.1) (list := fun p => p.2) (init := fun _ => [])
    (step := gateDepthStep)
    (ComputableInPolyTime.fst encNat (encList encG))
    (ComputableInPolyTime.snd encNat (encList encG))
    (ComputableInPolyTime.const []) computableInPolyTime_gateDepthStep
    (B := fun p => (encIn p).length * (2 * ((encIn p).length + 1) + 1))
    (PolyBounded.self.mul
      (((PolyBounded.const 2).mul (PolyBounded.self.add (.const 1))).add (.const 1)))
    fun p i _ => ?_
  have hbound : ∀ (gs : List (Unbounded.Op × List ℕ)),
      (gs.foldl (gateDepthStep p.1) []).length = gs.length ∧
      ∀ d ∈ gs.foldl (gateDepthStep p.1) [], d ≤ gs.length := by
    intro gs
    have haux : ∀ (gs : List (Unbounded.Op × List ℕ)) (ds : List ℕ),
        (∀ d ∈ ds, d ≤ ds.length) →
        (gs.foldl (gateDepthStep p.1) ds).length = ds.length + gs.length ∧
        ∀ d ∈ gs.foldl (gateDepthStep p.1) ds, d ≤ ds.length + gs.length := by
      intro gs
      induction gs with
      | nil => intro ds hds; exact ⟨by simp, by simpa using hds⟩
      | cons g gs ih =>
        intro ds hds
        simp only [List.foldl_cons, List.length_cons]
        have hstep_len : (gateDepthStep p.1 ds g).length = ds.length + 1 := by
          simp [gateDepthStep]
        have hstep_le : ∀ d ∈ gateDepthStep p.1 ds g, d ≤ (gateDepthStep p.1 ds g).length := by
          rw [hstep_len]; exact gateDepthStep_max_le p.1 ds g ds.length hds
        obtain ⟨hl, hm⟩ := ih (gateDepthStep p.1 ds g) hstep_le
        rw [hstep_len] at hl hm
        exact ⟨by omega, fun d hd => by have := hm d hd; omega⟩
    simpa using haux gs [] (fun _ h => by simp at h)
  obtain ⟨hlen_t, hle_t⟩ := hbound (p.2.take i)
  have ht_le : (p.2.take i).length ≤ (encIn p).length := by
    have h1 : (p.2.take i).length ≤ p.2.length := by simp
    have h2 : p.2.length ≤ (encList encG p.2).length := length_le_length_encList encG p.2
    have h3 : (encList encG p.2).length ≤ (encIn p).length := by
      simp only [encIn, length_encPair]; omega
    omega
  have hel_le : ∀ d ∈ (p.2.take i).foldl (gateDepthStep p.1) [],
      (encNat d).length ≤ (encIn p).length + 1 := by
    intro d hd
    rw [encNat_apply, Nat.size_eq_bits_len d]
    have hd_le := (hle_t d hd).trans ht_le
    exact (Nat.size_le_self d).trans (by omega)
  exact (length_encList_le encNat _ hel_le).trans (by
    rw [hlen_t]
    exact Nat.mul_le_mul_right _ ht_le)

end Papers.toc_v013a004
