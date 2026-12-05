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

public import Papers.arxiv_1704_08705.SmallTreeDecompFOM
public import Papers.arxiv_1704_08705.ZoneHierDefIso
import Mathlib.Tactic.Linarith

/-!
# FOM-Computable Small Hierarchical Definitions for Arbitrary `k`-Ordered Trees (Section 4.3)

Formalizes **Proposition 4.5** (`prop:hierarchical-def-arb`) of `arXiv:1704.08705`:

* `binEmbedInterp`: `(slotBits k + 1)`-dimensional FO interpretation mapping any `k`-ordered tree
  `T` of size `n ≥ 2` to its full-binary zone embedding `T.binEmbedTree`.
* `zonePullbackInterp`: 1-dimensional FO interpretation mapping `(T.binEmbedTree, P')` to the
  pullback hierarchical definition `(T, T.zoneHierDef P')`.
* `smallHierDef_arb_fomComputable` (**Proposition 4.5**): for every `k : ℕ` and finite label
  alphabet `A`, there is an FOM-computable function mapping every `k`-ordered tree `T` of size `n`
  to a hierarchical definition `(T, P)` of constant width `≤ 15 * (2k + 2)`, depth `O(log n)`, and
  `O(n / log n)` inequivalent patterns.
-/

public section

namespace Papers.arxiv_1704_08705

section ArbHierDef

open FirstOrder Language Structure
open Cslib.Logic.FO.Ordered (lexRank lexRank_apply lexRank_lt_iff)

/-! ### Merging `n = 1` and `n ≥ 2` FOM interpretations -/

/-- Formula asserting that the structure has size `1` (every element is `0`). -/
@[expose] def isSizeOneFOM {L : FirstOrder.Language} {α : Type} : FOMFormula L α :=
  FOMFormula.all (FOMFormula.isZero none)

theorem realize_isSizeOneFOM {L : FirstOrder.Language} {n : ℕ} (hn : 0 < n)
    [L.Structure (Fin n)] {α : Type} (env : α → Fin n) :
    (isSizeOneFOM (L := L)).Realize env ↔ n = 1 := by
  simp only [isSizeOneFOM, FOMFormula.realize_all, FOMFormula.realize_isZero, Option.elim_none]
  constructor
  · intro h
    by_contra hne
    have h1 : 1 < n := by omega
    have h0 := h ⟨1, h1⟩; dsimp at h0; omega
  · rintro rfl x; exact Fin.val_eq_zero x

/-- Combine a 1-dim interpretation `I₁` (used when `M.size = 1`) and a `d`-dim interpretation `I₂`
(used when `2 ≤ M.size`, with `0 < d`) into a single `d`-dim interpretation. -/
noncomputable def mergeSizeOneInterp {L L' : FirstOrder.Language} {d : ℕ} (hd : 0 < d)
    (I₁ : FOMInterp L L' 1) (I₂ : FOMInterp L L' d) : FOMInterp L L' d where
  domain := FOMFormula.or
    (FOMFormula.and isSizeOneFOM .top)
    (FOMFormula.and (FOMFormula.not isSizeOneFOM) I₂.domain)
  rel := fun {_} R => FOMFormula.or
    (FOMFormula.and isSizeOneFOM ((I₁.rel R).relabel fun p => (p.1, ⟨0, hd⟩)))
    (FOMFormula.and (FOMFormula.not isSizeOneFOM) (I₂.rel R))

theorem mergeSizeOneInterp_size_one {L L' : FirstOrder.Language} [L'.IsRelational] {d : ℕ}
    (hd : 0 < d) (I₁ : FOMInterp L L' 1) (I₂ : FOMInterp L L' d) (M : OrderedStruct L)
    (h1 : M.size = 1) (hpos1 : 0 < I₁.card M) :
    ∃ hpos : 0 < (mergeSizeOneInterp hd I₁ I₂).card M,
      (mergeSizeOneInterp hd I₁ I₂).mapOfPos M hpos = I₁.mapOfPos M hpos1 := by
  let _ := M.input
  have hs1 : ∀ {α : Type} (env : α → Fin M.size), (isSizeOneFOM (L := L)).Realize env := fun env =>
    (realize_isSizeOneFOM M.size_pos env).mpr h1
  obtain ⟨hc, hunr⟩ := FOMInterp.unrank_eq_of_strictMono (I := mergeSizeOneInterp hd I₁ I₂) (M := M)
    (m := 1) (fun _ _ => ⟨0, M.size_pos⟩)
    (fun _ => by simp [mergeSizeOneInterp, hs1])
    (fun x _ => ⟨0, funext fun i => Fin.ext (by have := (x i).isLt; omega)⟩)
    (fun a b hab => by exfalso; omega)
  have hc1 : I₁.card M = 1 := by
    have hle : I₁.card M ≤ 1 := by
      calc I₁.card M = (I₁.domainRanks M).card := (I₁.card_eq M).symm
        _ ≤ (Finset.univ : Finset (Fin (M.size ^ 1))).card := Finset.card_le_univ _
        _ = 1 := by simp [h1]
    omega
  have hceq : (mergeSizeOneInterp hd I₁ I₂).card M = I₁.card M := hc.trans hc1.symm
  refine ⟨hc.symm ▸ Nat.zero_lt_one, OrderedStruct.ext hceq fun {r} R x => ?_⟩
  change ((mergeSizeOneInterp hd I₁ I₂).rel R).Realize
      (fun p => (mergeSizeOneInterp hd I₁ I₂).unrank M (x p.1) p.2) ↔
    (I₁.rel R).Realize (fun p => I₁.unrank M (Fin.cast hceq (x p.1)) p.2)
  simp only [mergeSizeOneInterp, FOMFormula.realize_or, FOMFormula.realize_and,
    FOMFormula.realize_not, FOMFormula.realize_relabel, hs1, true_and, not_true_eq_false,
    false_and, or_false]
  refine iff_of_eq (congrArg (I₁.rel R).Realize (funext fun p => Fin.ext ?_))
  have hlt1 := (I₁.unrank M (Fin.cast hceq (x p.1)) p.2).isLt
  have hlt2 := ((mergeSizeOneInterp hd I₁ I₂).unrank M (x p.1) ⟨0, hd⟩).isLt
  dsimp only [Function.comp_apply]; omega

theorem mergeSizeOneInterp_ge_two {L L' : FirstOrder.Language} [L'.IsRelational] {d : ℕ}
    (hd : 0 < d) (I₁ : FOMInterp L L' 1) (I₂ : FOMInterp L L' d) (M : OrderedStruct L)
    (h2 : 2 ≤ M.size) (hpos2 : 0 < I₂.card M) :
    ∃ hpos : 0 < (mergeSizeOneInterp hd I₁ I₂).card M,
      (mergeSizeOneInterp hd I₁ I₂).mapOfPos M hpos = I₂.mapOfPos M hpos2 := by
  let _ := M.input
  have hns1 : ∀ {α : Type} (env : α → Fin M.size), ¬ (isSizeOneFOM (L := L)).Realize env :=
    fun env h => by have := (realize_isSizeOneFOM M.size_pos env).mp h; omega
  have hdom : ∀ x : Fin d → Fin M.size,
      (mergeSizeOneInterp hd I₁ I₂).domain.Realize x ↔ I₂.domain.Realize x := fun x => by
    simp [mergeSizeOneInterp, hns1]
  obtain ⟨hc, hunr⟩ := FOMInterp.unrank_eq_of_strictMono (I := mergeSizeOneInterp hd I₁ I₂) (M := M)
    (I₂.unrank M)
    (fun i => (hdom _).mpr (I₂.realize_domain_unrank i))
    (fun x hx => I₂.exists_unrank_eq ((hdom x).mp hx))
    I₂.strictMono_lexRank_unrank
  refine ⟨hc.symm ▸ hpos2, OrderedStruct.ext hc fun {r} R x => ?_⟩
  change ((mergeSizeOneInterp hd I₁ I₂).rel R).Realize
      (fun p => (mergeSizeOneInterp hd I₁ I₂).unrank M (x p.1) p.2) ↔
    (I₂.rel R).Realize (fun p => I₂.unrank M (Fin.cast hc (x p.1)) p.2)
  simp only [mergeSizeOneInterp, FOMFormula.realize_or, FOMFormula.realize_and,
    FOMFormula.realize_not, hns1, false_and, not_false_eq_true, true_and, false_or]
  exact iff_of_eq (congrArg (I₂.rel R).Realize (funext fun ⟨a, b⟩ => congrFun (hunr (x a)) b))

/-! ### Singleton hierarchical definition (for `n = 1`) -/

/-- Canonical hierarchical definition for any `k`-ordered tree of size `1`. -/
noncomputable def KOrderedTree.singletonHierDef {k n : ℕ} {A : Type*} (T : KOrderedTree k A n) :
    HierarchicalDef T where
  patterns := {Pattern.subtree T.root}
  all_valid := fun p hp => by rw [Finset.mem_singleton.mp hp]; trivial
  root_mem := Finset.mem_singleton_self _
  well_nested := fun p hp q hq => by
    rw [Finset.mem_singleton.mp hp, Finset.mem_singleton.mp hq]
    exact Or.inr (Or.inl (Pattern.subpat_refl T _))

theorem KOrderedTree.singletonHierDef_bounds {k n : ℕ} {A : Type*} (T : KOrderedTree k A n)
    (hn : n = 1) :
    T.singletonHierDef.depth = 0 ∧
    T.singletonHierDef.width = 1 ∧
    T.singletonHierDef.inequivCount ≤ 1 := by
  classical
  let P := T.singletonHierDef
  have hnodir : P.directSubpats (.subtree T.root) = ∅ := by
    ext q; simp only [HierarchicalDef.mem_directSubpats, Finset.notMem_empty, iff_false]
    intro hdir
    have hq : q = .subtree T.root := Finset.mem_singleton.mp hdir.1
    exact hdir.2.2.1.2 hq
  have hd : P.depth = 0 := by
    rw [HierarchicalDef.depth_eq_patDepth_root, P.patDepth_eq P.root_mem]
    simp [hnodir]
  have hbr : P.branchingSize (.subtree T.root) = 1 := by
    rw [P.branchingSize_eq, hnodir, Finset.card_empty, add_zero]
    have hbd : P.boundary (.subtree T.root) = Finset.univ := by
      ext x
      simp only [HierarchicalDef.mem_boundary, Finset.mem_univ, iff_true]
      refine ⟨T.root_anc x, fun q hq => ?_⟩
      have : q ∈ P.directSubpats (.subtree T.root) := P.mem_directSubpats.mpr hq
      rw [hnodir] at this; exact (Finset.notMem_empty _ this).elim
    rw [hbd, Finset.card_univ, Fintype.card_fin, hn]
  have hw : P.width = 1 := le_antisymm
    (P.width_le_iff.mpr fun p hp => by rw [Finset.mem_singleton.mp hp]; exact le_of_eq hbr)
    (hbr ▸ P.branchingSize_le_width P.root_mem)
  have hi : P.inequivCount ≤ 1 :=
    P.inequivCount_le_card.trans (by simp [P, KOrderedTree.singletonHierDef])
  exact ⟨hd, hw, hi⟩

/-- 1-dimensional FO interpretation producing `T.singletonHierDef` when `n = 1`. -/
noncomputable def singletonHierDefInterp (k : ℕ) (A : Type*) :
    FOMInterp (treeAncLanguage k A) (hierDefLanguage k A) 1 where
  domain := .top
  rel := fun {_} R => match R with
    | .edge d => treeEdgeFOM d (0, 0) (1, 0)
    | .label a => treeLabelFOM a (0, 0)
    | .anc => treeAncFOM (0, 0) (1, 0)
    | .subPat => treeIsRootFOM (0, 0)
    | .ctxPat => .bot

theorem singletonHierDefInterp_map {k n : ℕ} {A : Type*} (T : KOrderedTree k A n) :
    ∃ hpos : 0 < (singletonHierDefInterp k A).card T.toAncOrderedStruct,
      (singletonHierDefInterp k A).mapOfPos T.toAncOrderedStruct hpos =
        T.singletonHierDef.toOrderedStruct := by
  let _ : (treeAncLanguage k A).Structure (Fin n) := T.toAncStructure
  obtain ⟨hc, hunr⟩ := FOMInterp.unrank_eq_of_strictMono (I := singletonHierDefInterp k A)
    (M := T.toAncOrderedStruct) (fun i _ => i)
    (fun _ => by simp [singletonHierDefInterp])
    (fun x _ => ⟨x 0, funext fun j => congrArg x (Subsingleton.elim 0 j)⟩)
    (fun _ _ h => by simpa [lexRank_apply] using h)
  have hc' : (singletonHierDefInterp k A).card T.toAncOrderedStruct = n := hc
  refine ⟨hc'.symm ▸ T.size_pos, OrderedStruct.ext hc' fun {r} R x => ?_⟩
  let env : Fin r × Fin 1 → Fin n :=
    fun p => (singletonHierDefInterp k A).unrank T.toAncOrderedStruct (x p.1) p.2
  have hux : ∀ p : Fin r, env (p, 0) = Fin.cast hc' (x p) := fun p => congrFun (hunr (x p)) 0
  cases R with
  | edge d =>
      change (treeEdgeFOM (k := k) (A := A) d (0, 0) (1, 0)).Realize env ↔
        T.succ (Fin.cast hc' (x 0)) d = some (Fin.cast hc' (x 1))
      simp only [realize_treeEdgeFOM, hux]
  | label a =>
      change (treeLabelFOM (k := k) (A := A) a (0, 0)).Realize env ↔
        T.label (Fin.cast hc' (x 0)) a
      simp only [realize_treeLabelFOM, hux]
  | anc =>
      change (treeAncFOM (k := k) (A := A) (0, 0) (1, 0)).Realize env ↔
        T.Anc (Fin.cast hc' (x 0)) (Fin.cast hc' (x 1))
      simp only [realize_treeAncFOM, hux]
  | subPat =>
      change (treeIsRootFOM (k := k) (A := A) (0, 0)).Realize env ↔
        Pattern.subtree (Fin.cast hc' (x 0)) ∈ ({Pattern.subtree T.root} : Finset (Pattern n))
      simp only [realize_treeIsRootFOM, hux, Finset.mem_singleton, Pattern.subtree.injEq]
  | ctxPat =>
      change (FOMFormula.bot : FOMFormula (treeAncLanguage k A) _).Realize env ↔
        Pattern.context (Fin.cast hc' (x 0)) (Fin.cast hc' (x 1)) ∈
          ({Pattern.subtree T.root} : Finset (Pattern n))
      simp

/-! ### FO interpretation `binEmbedInterp`: `T ↦ T.binEmbedTree` (for `n ≥ 2`) -/

/-- Number of bits needed to encode a zone slot in `Fin (2k + 1)`. Always positive. -/
@[expose] def slotBits (k : ℕ) : ℕ := Nat.log 2 (2 * k) + 1

theorem slotBits_pos (k : ℕ) : 0 < slotBits k := Nat.succ_pos _

theorem lt_two_pow_slotBits (k : ℕ) (j : Fin (2 * k + 1)) : j.val < 2 ^ slotBits k :=
  lt_of_le_of_lt (Nat.le_of_lt_succ j.isLt) (Nat.lt_pow_succ_log_self (by decide) (2 * k))

/-- Formula asserting `x = 1` (`0` is the predecessor of `x`). -/
private def zoneIsOneFOM {L : FirstOrder.Language} {α : Type} (x : α) : FOMFormula L α :=
  FOMFormula.ex (FOMFormula.and (FOMFormula.isZero none) (FOMFormula.isSucc none (some x)))

private theorem realize_zoneIsOneFOM {L : FirstOrder.Language} {n : ℕ} [L.Structure (Fin n)]
    {α : Type} (x : α) (env : α → Fin n) :
    (zoneIsOneFOM (L := L) x).Realize env ↔ (env x).val = 1 := by
  simp only [zoneIsOneFOM, FOMFormula.realize_ex, FOMFormula.realize_and, FOMFormula.realize_isZero,
    FOMFormula.realize_isSucc, Option.elim_none, Option.elim_some]
  constructor
  · rintro ⟨z, hz, hs⟩; omega
  · intro h1; exact ⟨⟨0, by have := (env x).isLt; omega⟩, rfl, by dsimp; omega⟩

/-- FO formula asserting that the `slotBits k` bit-coordinates `xs 1, ..., xs (slotBits k)`
encode the constant slot `j : Fin (2 * k + 1)` in MSB-first binary. -/
noncomputable def slotEqFOM {L : FirstOrder.Language} {α : Type} (k : ℕ)
    (j : Fin (2 * k + 1)) (xs : Fin (slotBits k + 1) → α) : FOMFormula L α :=
  FOMFormula.iAnd fun b : Fin (slotBits k) =>
    if j.val.testBit (slotBits k - 1 - b.val) then zoneIsOneFOM (xs b.succ)
    else FOMFormula.isZero (xs b.succ)

/-- Encode `(v, j) : Fin n × Fin (2 * k + 1)` as a `(slotBits k + 1)`-tuple on `Fin n` (`n ≥ 2`)
with `v` in coordinate `0` and MSB-first bits of `j` in coordinates `1 .. slotBits k`. -/
def slotTuple {k n : ℕ} (hn : 2 ≤ n) (p : Fin n × Fin (2 * k + 1)) :
    Fin (slotBits k + 1) → Fin n :=
  Fin.cases p.1 fun b =>
    ⟨if p.2.val.testBit (slotBits k - 1 - b.val) then 1 else 0, by split_ifs <;> omega⟩

theorem realize_slotEqFOM {L : FirstOrder.Language} {k n : ℕ} (hn : 2 ≤ n)
    [L.Structure (Fin n)] {α : Type} (j : Fin (2 * k + 1))
    (xs : Fin (slotBits k + 1) → α) (env : α → Fin n) :
    (slotEqFOM (L := L) k j xs).Realize env ↔
      (fun c => env (xs c)) = slotTuple hn (env (xs 0), j) := by
  simp only [slotEqFOM, FOMFormula.realize_iAnd]
  constructor
  · intro h
    funext c
    refine Fin.cases rfl (fun b => ?_) c
    have hb := h b
    dsimp only [slotTuple, Fin.cases_succ]
    apply Fin.ext
    split_ifs at hb ⊢ with htb
    · exact (realize_zoneIsOneFOM (xs b.succ) env).mp hb
    · exact (FOMFormula.realize_isZero (xs b.succ) env).mp hb
  · intro heq b
    have hb := congrFun heq b.succ
    dsimp only [slotTuple, Fin.cases_succ] at hb
    split_ifs with htb
    · rw [realize_zoneIsOneFOM, hb]; simp [htb]
    · rw [FOMFormula.realize_isZero, hb]; simp [htb]

theorem slotTuple_inj {k n : ℕ} (hn : 2 ≤ n) {p₁ p₂ : Fin n × Fin (2 * k + 1)}
    (h : slotTuple hn p₁ = slotTuple hn p₂) : p₁ = p₂ := by
  have h1 : p₁.1 = p₂.1 := congrFun h 0
  have h2 : p₁.2 = p₂.2 := by
    apply Fin.ext
    refine Nat.eq_of_testBit_eq fun r => ?_
    by_cases hr : r < slotBits k
    · let b : Fin (slotBits k) := ⟨slotBits k - 1 - r, by omega⟩
      have hb := congrArg Fin.val (congrFun h b.succ)
      dsimp only [slotTuple, Fin.cases_succ] at hb
      have hidx : slotBits k - 1 - b.val = r := by dsimp [b]; omega
      rw [hidx] at hb
      cases htb1 : p₁.2.val.testBit r <;> cases htb2 : p₂.2.val.testBit r <;> simp_all
    · have ht1 : p₁.2.val.testBit r = false :=
        Nat.testBit_lt_two_pow ((lt_two_pow_slotBits k p₁.2).trans_le
          (Nat.pow_le_pow_right (by decide) (by omega)))
      have ht2 : p₂.2.val.testBit r = false :=
        Nat.testBit_lt_two_pow ((lt_two_pow_slotBits k p₂.2).trans_le
          (Nat.pow_le_pow_right (by decide) (by omega)))
      rw [ht1, ht2]
  exact Prod.ext h1 h2

/-- `lexRank ∘ slotTuple` is strictly monotone with respect to `finProdFinEquiv`. -/
theorem slotTuple_strictMono_lexRank {k n : ℕ} (hn : 2 ≤ n)
    {p₁ p₂ : Fin n × Fin (2 * k + 1)} (hlt : finProdFinEquiv p₁ < finProdFinEquiv p₂) :
    lexRank (slotTuple hn p₁) < lexRank (slotTuple hn p₂) := by
  rw [lexRank_lt_iff]
  have hval : p₁.1.val * (2 * k + 1) + p₁.2.val < p₂.1.val * (2 * k + 1) + p₂.2.val := by
    have hlt' : (finProdFinEquiv p₁).val < (finProdFinEquiv p₂).val := Fin.lt_def.mp hlt
    simp only [finProdFinEquiv, Equiv.coe_fn_mk, Fin.val_mk] at hlt'
    linarith
  by_cases hv : p₁.1 < p₂.1
  · refine ⟨0, hv, fun c hc => absurd hc (Fin.not_lt_zero _)⟩
  · have hveq : p₁.1 = p₂.1 := by
      apply Fin.ext
      have h1 := p₁.2.isLt; have h2 := p₂.2.isLt
      have hle : p₁.1.val ≤ p₂.1.val := by nlinarith
      have hge : p₂.1.val ≤ p₁.1.val := by omega
      omega
    have hjlt : p₁.2.val < p₂.2.val := by
      have h1eq : p₁.1.val = p₂.1.val := congrArg Fin.val hveq
      rw [h1eq] at hval; omega
    -- Find the highest bit `< slotBits k` where `p₁.2` and `p₂.2` differ
    let diff := (Finset.univ : Finset (Fin (slotBits k))).filter fun b =>
      p₁.2.val.testBit (slotBits k - 1 - b.val) ≠ p₂.2.val.testBit (slotBits k - 1 - b.val)
    have hdiff_ne : diff.Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      have hEq : p₁.2 = p₂.2 := by
        apply Fin.ext; refine Nat.eq_of_testBit_eq fun r => ?_
        by_cases hr : r < slotBits k
        · let b : Fin (slotBits k) := ⟨slotBits k - 1 - r, by omega⟩
          have hnot : b ∉ diff := by rw [hempty]; exact Finset.notMem_empty _
          simp only [diff, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hnot
          have hidx : slotBits k - 1 - b.val = r := by dsimp [b]; omega
          rwa [hidx] at hnot
        · rw [Nat.testBit_lt_two_pow ((lt_two_pow_slotBits k p₁.2).trans_le
              (Nat.pow_le_pow_right (by decide) (by omega))),
            Nat.testBit_lt_two_pow ((lt_two_pow_slotBits k p₂.2).trans_le
              (Nat.pow_le_pow_right (by decide) (by omega)))]
      omega
    let b₀ := diff.min' hdiff_ne
    have hb0_diff : p₁.2.val.testBit (slotBits k - 1 - b₀.val) ≠
        p₂.2.val.testBit (slotBits k - 1 - b₀.val) :=
      (Finset.mem_filter.mp (diff.min'_mem hdiff_ne)).2
    have hhigher : ∀ r, slotBits k - 1 - b₀.val < r → p₁.2.val.testBit r = p₂.2.val.testBit r := by
      intro r hr
      by_cases hrl : r < slotBits k
      · let b : Fin (slotBits k) := ⟨slotBits k - 1 - r, by omega⟩
        have hblt : b < b₀ := Fin.lt_def.mpr (by dsimp [b]; omega)
        have hnot : b ∉ diff := fun hm => not_lt_of_ge (diff.min'_le b hm) hblt
        simp only [diff, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hnot
        have hidx : slotBits k - 1 - b.val = r := by dsimp [b]; omega
        rwa [hidx] at hnot
      · rw [Nat.testBit_lt_two_pow ((lt_two_pow_slotBits k p₁.2).trans_le
            (Nat.pow_le_pow_right (by decide) (by omega))),
          Nat.testBit_lt_two_pow ((lt_two_pow_slotBits k p₂.2).trans_le
            (Nat.pow_le_pow_right (by decide) (by omega)))]
    -- Since `p₁.2.val < p₂.2.val`, at the highest differing bit we must have `false` vs `true`!
    have hbit01 : p₁.2.val.testBit (slotBits k - 1 - b₀.val) = false ∧
        p₂.2.val.testBit (slotBits k - 1 - b₀.val) = true := by
      set r₀ := slotBits k - 1 - b₀.val
      -- Show `p₁.2.val / 2^(r₀+1) = p₂.2.val / 2^(r₀+1)` from `hhigher`, then compare at `r₀`
      have hq : p₁.2.val / 2 ^ (r₀ + 1) = p₂.2.val / 2 ^ (r₀ + 1) := by
        refine Nat.eq_of_testBit_eq fun s => ?_
        rw [Nat.testBit_div_two_pow, Nat.testBit_div_two_pow, add_comm s (r₀ + 1)]
        exact hhigher (r₀ + 1 + s) (by omega)
      have h1mod := Nat.div_add_mod p₁.2.val (2 ^ (r₀ + 1))
      have h2mod := Nat.div_add_mod p₂.2.val (2 ^ (r₀ + 1))
      have hmod_lt : p₁.2.val % 2 ^ (r₀ + 1) < p₂.2.val % 2 ^ (r₀ + 1) := by
        rw [hq] at h1mod; omega
      have htb_iff : ∀ m : ℕ, m.testBit r₀ = true ↔ 2 ^ r₀ ≤ m % 2 ^ (r₀ + 1) := by
        intro m
        rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_eq]
        have h1 : m % 2 ^ (r₀ + 1) / 2 ^ r₀ = m / 2 ^ r₀ % 2 := by
          rw [pow_succ, Nat.mod_mul_right_div_self]
        have hlt2 : m % 2 ^ (r₀ + 1) < 2 ^ r₀ * 2 := by
          rw [← pow_succ]; exact Nat.mod_lt _ (Nat.two_pow_pos _)
        have hpos := Nat.two_pow_pos r₀
        constructor
        · intro h
          rw [← h1] at h
          have h' := (Nat.le_div_iff_mul_le hpos).mp (by omega : 1 ≤ m % 2 ^ (r₀ + 1) / 2 ^ r₀)
          simpa using h'
        · intro h
          rw [← h1]
          have hge1 : 1 ≤ m % 2 ^ (r₀ + 1) / 2 ^ r₀ :=
            (Nat.le_div_iff_mul_le hpos).mpr (by simpa using h)
          have hlt2' : m % 2 ^ (r₀ + 1) / 2 ^ r₀ < 2 :=
            (Nat.div_lt_iff_lt_mul hpos).mpr (by rw [mul_comm]; exact hlt2)
          omega
      cases ht1 : p₁.2.val.testBit r₀ <;> cases ht2 : p₂.2.val.testBit r₀
      · exact absurd (ht1.trans ht2.symm) hb0_diff
      · exact ⟨rfl, rfl⟩
      · exfalso
        have hge := (htb_iff p₁.2.val).mp ht1
        have hlt2 : p₂.2.val % 2 ^ (r₀ + 1) < 2 ^ r₀ := by
          by_contra hc; push Not at hc
          have := (htb_iff p₂.2.val).mpr hc; rw [ht2] at this; cases this
        omega
      · exact absurd (ht1.trans ht2.symm) hb0_diff
    refine ⟨b₀.succ, ?_, fun c => Fin.cases (fun _ => hveq) (fun b hb => ?_) c⟩
    · dsimp only [slotTuple, Fin.cases_succ]
      simp [hbit01.1, hbit01.2]
    · have hblt : b < b₀ := Fin.succ_lt_succ_iff.mp hb
      have hnot : b ∉ diff := fun hm => not_lt_of_ge (diff.min'_le b hm) hblt
      simp only [diff, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hnot
      dsimp only [slotTuple, Fin.cases_succ]
      simp [hnot]

/-- `(slotBits k + 1)`-dimensional FO interpretation mapping a `k`-ordered tree `T` (`n ≥ 2`) to
its full-binary zone embedding `T.binEmbedTree`. -/
noncomputable def binEmbedInterp (k : ℕ) (A : Type*) :
    FOMInterp (treeAncLanguage k A) (treeAncLanguage 2 (Option (Option A))) (slotBits k + 1) where
  domain := FOMFormula.iOr fun j : Fin (2 * k + 1) =>
    FOMFormula.and (slotEqFOM k j id)
      (if j.val % 2 = 0 then .top
       else if h : j.val / 2 < k then
         FOMFormula.not (FOMFormula.ex (treeEdgeFOM ⟨j.val / 2, h⟩ (some 0) none))
       else .bot)
  rel := fun {_} R => match R with
    | .edge d => FOMFormula.iOr fun j : Fin (2 * k + 1) =>
        FOMFormula.and (slotEqFOM k j fun c => (0, c))
          (FOMFormula.iOr fun j' : Fin (2 * k + 1) =>
            FOMFormula.and (slotEqFOM k j' fun c => (1, c))
              (if h : j.val % 2 = 0 ∧ j.val < 2 * k then
                if d = 0 then
                  if j'.val = 0 then treeEdgeFOM ⟨j.val / 2, by omega⟩ (0, 0) (1, 0)
                  else if j'.val = j.val + 1 then
                    FOMFormula.and (FOMFormula.eq (0, 0) (1, 0))
                      (FOMFormula.not (FOMFormula.ex
                        (treeEdgeFOM ⟨j.val / 2, by omega⟩ (some (0, 0)) none)))
                  else .bot
                else
                  if j'.val = j.val + 2 then FOMFormula.eq (0, 0) (1, 0) else .bot
              else .bot))
    | .label o => match o with
        | none => slotEqFOM k ⟨0, Nat.zero_lt_succ _⟩ fun c => (0, c)
        | some none => FOMFormula.iOr fun j : Fin (2 * k + 1) =>
            if h : j.val % 2 = 0 ∧ j.val / 2 < k then
              FOMFormula.and (slotEqFOM k j fun c => (0, c))
                (FOMFormula.ex (treeEdgeFOM ⟨j.val / 2, h.2⟩ (some (0, 0)) none))
            else .bot
        | some (some a) => FOMFormula.and (slotEqFOM k ⟨0, Nat.zero_lt_succ _⟩ fun c => (0, c))
            (treeLabelFOM a (0, 0))
    | .anc => FOMFormula.iOr fun j : Fin (2 * k + 1) =>
        FOMFormula.and (slotEqFOM k j fun c => (0, c))
          (FOMFormula.iOr fun j' : Fin (2 * k + 1) =>
            FOMFormula.and (slotEqFOM k j' fun c => (1, c))
              (FOMFormula.or
                (if j = j' ∨ (j.val % 2 = 0 ∧ j.val < j'.val) then FOMFormula.eq (0, 0) (1, 0)
                 else .bot)
                (if j.val % 2 = 0 then
                  FOMFormula.iOr fun i : Fin k =>
                    if j.val ≤ 2 * i.val then
                      FOMFormula.ex (FOMFormula.and
                        (treeEdgeFOM i (some (0, 0)) none)
                        (treeAncFOM none (some (1, 0))))
                    else .bot
                 else .bot)))

theorem binEmbedInterp_map {k n : ℕ} {A : Type*} (T : KOrderedTree k A n) (hn : 2 ≤ n) :
    ∃ hpos : 0 < (binEmbedInterp k A).card T.toAncOrderedStruct,
      (binEmbedInterp k A).mapOfPos T.toAncOrderedStruct hpos =
        T.binEmbedTree.toAncOrderedStruct := by
  let _ : (treeAncLanguage k A).Structure (Fin n) := T.toAncStructure
  have hdom_iff : ∀ x : Fin (slotBits k + 1) → Fin n,
      (binEmbedInterp k A).domain.Realize x ↔
        ∃ j : Fin (2 * k + 1), x = slotTuple hn (x 0, j) ∧ T.IsBinEmbedNode (x 0, j) := by
    intro x
    simp only [binEmbedInterp, FOMFormula.realize_iOr, FOMFormula.realize_and,
      realize_slotEqFOM hn, id_eq]
    refine exists_congr fun j => and_congr Iff.rfl ?_
    rw [KOrderedTree.isBinEmbedNode_iff]
    dsimp only
    by_cases heven : j.val % 2 = 0
    · simp [heven]
    · by_cases hlt : j.val / 2 < k
      · simp only [heven, ↓reduceIte, hlt, ↓reduceDIte, FOMFormula.realize_not,
          FOMFormula.realize_ex, realize_treeEdgeFOM, Option.elim_some, Option.elim_none,
          false_or]
        constructor
        · intro hno
          cases hs : T.succ (x 0) ⟨j.val / 2, hlt⟩ with
          | none => exact ⟨trivial, hs⟩
          | some c => exact absurd ⟨c, hs⟩ hno
        · rintro ⟨_, hnone⟩ ⟨c, hc⟩; rw [hnone] at hc; cases hc
      · simp [heven, hlt]
  let g : Fin T.binEmbedCodes.card → Fin (slotBits k + 1) → Fin n :=
    fun idx => slotTuple hn (T.binEmbedNode idx)
  obtain ⟨hc, hunr⟩ := FOMInterp.unrank_eq_of_strictMono (I := binEmbedInterp k A)
    (M := T.toAncOrderedStruct) g
    (fun idx => (hdom_iff _).mpr ⟨(T.binEmbedNode idx).2, rfl, T.binEmbedNode_valid idx⟩)
    (fun x hx => by
      obtain ⟨j, hxeq, hval⟩ := (hdom_iff x).mp hx
      obtain ⟨idx, hidx⟩ := T.exists_binEmbedIdx hval
      exact ⟨idx, by dsimp only [g]; rw [hidx, ← hxeq]⟩)
    (fun a b hab => slotTuple_strictMono_lexRank hn (T.binEmbedNode_strictMono_lex hab))
  have hc' : (binEmbedInterp k A).card T.toAncOrderedStruct = T.binEmbedCodes.card := hc
  refine ⟨hc'.symm ▸ T.binEmbedTree.size_pos, OrderedStruct.ext hc' fun {r} R x => ?_⟩
  let x' : Fin r → Fin T.binEmbedCodes.card := fun p => Fin.cast hc' (x p)
  let env : Fin r × Fin (slotBits k + 1) → Fin n :=
    fun p => (binEmbedInterp k A).unrank T.toAncOrderedStruct (x p.1) p.2
  have hslot : ∀ p : Fin r, (fun c => env (p, c)) =
      slotTuple hn (T.binEmbedNode (x' p)) := fun p => hunr (x p)
  have hslot_eq : ∀ (p : Fin r) (j : Fin (2 * k + 1)),
      (slotEqFOM (L := treeAncLanguage k A) k j fun c => (p, c)).Realize env ↔
        j = (T.binEmbedNode (x' p)).2 := by
    intro p j
    rw [realize_slotEqFOM hn, hslot p]
    have h0 : env (p, 0) = (T.binEmbedNode (x' p)).1 := congrFun (hslot p) 0
    rw [h0]
    exact ⟨fun h => (congrArg Prod.snd (slotTuple_inj hn h)).symm, fun h => by rw [h]⟩
  have h0_eq : ∀ p : Fin r, env (p, 0) = (T.binEmbedNode (x' p)).1 :=
    fun p => congrFun (hslot p) 0
  cases R with
  | edge d =>
      change ((binEmbedInterp k A).rel (TreeAncRel.edge d)).Realize env ↔
        T.binEmbedTree.succ (x' 0) d = some (x' 1)
      rw [KOrderedTree.binEmbedTree_succ, KOrderedTree.binEmbedSucc_eq_some_iff]
      simp only [binEmbedInterp, FOMFormula.realize_iOr, FOMFormula.realize_and, hslot_eq,
        exists_eq_left]
      set a := x' 0
      set b := x' 1
      by_cases hcond : (T.binEmbedNode a).2.val % 2 = 0 ∧ (T.binEmbedNode a).2.val < 2 * k
      · rw [dite_eq_left hcond]
        refine Iff.trans ?_ ⟨fun h => ⟨hcond.1, hcond.2, h⟩, fun ⟨_, _, h⟩ => h⟩
        by_cases hd0 : d = 0
        · subst hd0
          have h01 : (0 : Fin 2) ≠ 1 := by decide
          simp only [↓reduceIte, true_and, h01, false_and, or_false]
          by_cases hj1 : (T.binEmbedNode b).2.val = 0
          · simp only [hj1, ↓reduceIte, realize_treeEdgeFOM, h0_eq]
            constructor
            · intro hs
              refine Or.inl ⟨(T.binEmbedNode b).1, hs, T.binEmbedNode_injective ?_⟩
              rw [KOrderedTree.binEmbedNode_phi]
              exact Prod.ext rfl (Fin.ext hj1)
            · rintro (⟨c, hsc, hb⟩ | ⟨_, hnb⟩)
              · have hc1 : (T.binEmbedNode b).1 = c := by
                  rw [hb, KOrderedTree.binEmbedNode_phi]
                change T.succ (T.binEmbedNode a).1 _ = some (T.binEmbedNode b).1
                rwa [hc1]
              · have := congrArg (fun z => z.2.val) hnb; dsimp at this; omega
          · by_cases hj1' : (T.binEmbedNode b).2.val = (T.binEmbedNode a).2.val + 1
            · simp only [hj1, ↓reduceIte]
              simp only [hj1', ↓reduceIte, FOMFormula.realize_and, FOMFormula.realize_eq,
                FOMFormula.realize_not, FOMFormula.realize_ex, realize_treeEdgeFOM,
                Option.elim_some, Option.elim_none, h0_eq]
              constructor
              · rintro ⟨h01, hno⟩
                refine Or.inr ⟨?_, Prod.ext h01.symm (Fin.ext hj1')⟩
                cases hs : T.succ (T.binEmbedNode a).1
                  ⟨(T.binEmbedNode a).2.val / 2, by omega⟩ with
                | none => rfl
                | some c => exact absurd ⟨c, hs⟩ hno
              · rintro (⟨c, _, hb⟩ | ⟨hnone, hnb⟩)
                · have := congrArg (fun z => z.2.val) (hb ▸ T.binEmbedNode_phi c)
                  dsimp at this; omega
                · refine ⟨(congrArg Prod.fst hnb).symm, fun ⟨c, hc⟩ => ?_⟩
                  change T.succ (T.binEmbedNode a).1 _ = some c at hc
                  rw [hnone] at hc; cases hc
            · simp only [hj1, hj1', ↓reduceIte, FOMFormula.realize_bot, false_iff]
              rintro (⟨c, _, hb⟩ | ⟨_, hnb⟩)
              · have := congrArg (fun z => z.2.val) (hb ▸ T.binEmbedNode_phi c)
                dsimp at this; omega
              · have := congrArg (fun z => z.2.val) hnb; dsimp at this; omega
        · have hd1 : d = 1 := by fin_cases d <;> simp_all
          subst hd1
          have h10 : (1 : Fin 2) ≠ 0 := by decide
          simp only [h10, ↓reduceIte, false_and, true_and, false_or]
          by_cases hj2 : (T.binEmbedNode b).2.val = (T.binEmbedNode a).2.val + 2
          · simp only [hj2, ↓reduceIte, FOMFormula.realize_eq, h0_eq]
            exact ⟨fun h01 => Prod.ext h01.symm (Fin.ext hj2),
              fun hnb => (congrArg Prod.fst hnb).symm⟩
          · simp only [hj2, ↓reduceIte, FOMFormula.realize_bot, false_iff]
            intro hnb; have := congrArg (fun z => z.2.val) hnb; dsimp at this; omega
      · rw [dite_eq_right hcond]
        simp only [FOMFormula.realize_bot, false_iff]
        rintro ⟨h1, h2, _⟩; exact hcond ⟨h1, h2⟩
  | label o =>
      change ((binEmbedInterp k A).rel (TreeAncRel.label o)).Realize env ↔
        T.binEmbedTree.label (x' 0) o
      rw [KOrderedTree.binEmbedTree_label_iff]
      cases o with
      | none =>
          change (slotEqFOM (L := treeAncLanguage k A) k ⟨0, _⟩ fun c => (0, c)).Realize env ↔
            (T.binEmbedSlot (x' 0)).val = 0
          rw [hslot_eq 0 ⟨0, _⟩]
          exact ⟨fun h => congrArg Fin.val h.symm, fun h => Fin.ext h.symm⟩
      | some o' =>
          cases o' with
          | none =>
              simp only [binEmbedInterp, FOMFormula.realize_iOr]
              constructor
              · rintro ⟨j, hj⟩
                split_ifs at hj with hcond
                · simp only [FOMFormula.realize_and, hslot_eq, FOMFormula.realize_ex,
                    realize_treeEdgeFOM, Option.elim_some, Option.elim_none, h0_eq] at hj
                  obtain ⟨rfl, c, hc_s⟩ := hj
                  exact ⟨hcond.1, hcond.2, Option.isSome_iff_exists.mpr ⟨c, hc_s⟩⟩
                · exact hj.elim
              · rintro ⟨heven, hlt, hsome⟩
                refine ⟨(T.binEmbedNode (x' 0)).2, ?_⟩
                simp only [KOrderedTree.binEmbedSlot_eq,
                  KOrderedTree.binEmbedOwner_eq] at heven hlt hsome
                simp only [heven, hlt, and_self, ↓reduceDIte, FOMFormula.realize_and, hslot_eq,
                  true_and, FOMFormula.realize_ex, realize_treeEdgeFOM, Option.elim_some,
                  Option.elim_none, h0_eq]
                exact ⟨Option.get _ hsome, (Option.some_get hsome).symm⟩
          | some a =>
              change (FOMFormula.and (slotEqFOM k ⟨0, Nat.zero_lt_succ _⟩ fun c => (0, c))
                (treeLabelFOM a (0, 0))).Realize env ↔
                (T.binEmbedSlot (x' 0)).val = 0 ∧ T.label (T.binEmbedOwner (x' 0)) a
              simp only [FOMFormula.realize_and, hslot_eq, realize_treeLabelFOM, h0_eq,
                KOrderedTree.binEmbedSlot_eq, KOrderedTree.binEmbedOwner_eq]
              exact and_congr ⟨fun h => congrArg Fin.val h.symm, fun h => Fin.ext h.symm⟩ Iff.rfl
  | anc =>
      change ((binEmbedInterp k A).rel TreeAncRel.anc).Realize env ↔
        T.binEmbedTree.Anc (x' 0) (x' 1)
      rw [T.binEmbedTree_anc_iff]
      simp only [binEmbedInterp, FOMFormula.realize_iOr, FOMFormula.realize_and, hslot_eq,
        exists_eq_left, FOMFormula.realize_or, KOrderedTree.binAnc_iff]
      set p₀ := T.binEmbedNode (x' 0)
      set p₁ := T.binEmbedNode (x' 1)
      refine or_congr ?_ ?_
      · by_cases h : p₀.2 = p₁.2 ∨ (p₀.2.val % 2 = 0 ∧ p₀.2.val < p₁.2.val)
        · simp only [h, ↓reduceIte, FOMFormula.realize_eq, h0_eq, and_true]; rfl
        · simp only [h, ↓reduceIte, FOMFormula.realize_bot, and_false]
      · by_cases heven : p₀.2.val % 2 = 0
        · simp only [heven, ↓reduceIte, true_and, FOMFormula.realize_iOr]
          refine exists_congr fun i => ?_
          by_cases hle : p₀.2.val ≤ 2 * i.val
          · simp only [hle, ↓reduceIte, true_and, FOMFormula.realize_ex, FOMFormula.realize_and,
              realize_treeEdgeFOM, realize_treeAncFOM, Option.elim_some, Option.elim_none, h0_eq]
            rfl
          · simp only [hle, ↓reduceIte, FOMFormula.realize_bot, false_and, exists_false]
        · simp only [heven, ↓reduceIte, FOMFormula.realize_bot, false_and]

/-! ### 1-dimensional FO pullback interpretation `zonePullbackInterp` -/

/-- FO formula expressing `KOrderedTree.RightWalk T' m u v` in `hierDefLanguage 2 B`. -/
@[expose] def hdRightWalkFOM {B : Type*} {α : Type} :
    ℕ → α → α → FOMFormula (hierDefLanguage 2 B) α
  | 0, u, v => FOMFormula.eq u v
  | m + 1, u, v => FOMFormula.ex (FOMFormula.and
      (hdEdgeFOM 1 (some u) none)
      (hdRightWalkFOM m none (some v)))

theorem realize_hdRightWalkFOM {B : Type*} {N : ℕ} {T' : KOrderedTree 2 B N}
    (P' : HierarchicalDef T') (m : ℕ) {α : Type} (u v : α) (env : α → Fin N) :
    (hdRightWalkFOM (B := B) m u v).Realize (inst := P'.toStructure) env ↔
      KOrderedTree.RightWalk T' m (env u) (env v) := by
  let _ := P'.toStructure
  induction m generalizing α with
  | zero => simp [hdRightWalkFOM, KOrderedTree.rightWalk_zero]
  | succ m ih =>
      simp only [hdRightWalkFOM, KOrderedTree.rightWalk_succ, FOMFormula.realize_ex,
        FOMFormula.realize_and, realize_hdEdgeFOM, ih, Option.elim_some, Option.elim_none]

/-- FO formula for `T'.ProperAnc u v` in `hierDefLanguage 2 B`. -/
@[expose] def hdProperAncFOM {B : Type*} {α : Type} (u v : α) :
    FOMFormula (hierDefLanguage 2 B) α :=
  FOMFormula.and (hdAncFOM u v) (FOMFormula.not (FOMFormula.eq u v))

theorem realize_hdProperAncFOM {B : Type*} {N : ℕ} {T' : KOrderedTree 2 B N}
    (P' : HierarchicalDef T') {α : Type} (u v : α) (env : α → Fin N) :
    (hdProperAncFOM (B := B) u v).Realize (inst := P'.toStructure) env ↔
      T'.ProperAnc (env u) (env v) := by
  let _ := P'.toStructure
  simp only [hdProperAncFOM, FOMFormula.realize_and, realize_hdAncFOM, FOMFormula.realize_not,
    FOMFormula.realize_eq, T'.properAnc_iff]

/-- FO formula asserting that `y` belongs to the zone of zone-root `x` (`owner y = owner x` when
`T'.label x none`). -/
noncomputable def sameZoneFOM {A : Type*} {α : Type} (x y : α) :
    FOMFormula (hierDefLanguage 2 (Option (Option A))) α :=
  FOMFormula.and (hdAncFOM x y)
    (FOMFormula.all (FOMFormula.imp
      (FOMFormula.and (hdProperAncFOM (some x) none) (hdAncFOM none (some y)))
      (FOMFormula.not (hdLabelFOM none none))))

theorem realize_sameZoneFOM {k n : ℕ} {A : Type*} {T : KOrderedTree k A n}
    (P' : HierarchicalDef T.binEmbedTree) {α : Type} (x y : α) (env : α → Fin T.binEmbedCodes.card)
    (v : Fin n) (hx : env x = T.binEmbedPhi v) :
    (sameZoneFOM (A := A) x y).Realize (inst := P'.toStructure) env ↔
      T.binEmbedOwner (env y) = v := by
  let _ := P'.toStructure
  let T' := T.binEmbedTree
  simp only [sameZoneFOM, FOMFormula.realize_and, realize_hdAncFOM, FOMFormula.realize_all,
    FOMFormula.realize_imp, realize_hdProperAncFOM, FOMFormula.realize_not, realize_hdLabelFOM,
    Option.elim_some, Option.elim_none, hx]
  constructor
  · rintro ⟨hvy, hno⟩
    by_contra hne
    have hv_anc : T.Anc v (T.binEmbedOwner (env y)) :=
      T.binEmbedOwner_phi v ▸ T.binEmbedTree_owner_anc hvy
    have hpa : T'.ProperAnc (T.binEmbedPhi v) (T.binEmbedPhi (T.binEmbedOwner (env y))) :=
      T'.properAnc_iff.mpr ⟨(T.binEmbedTree_anc_phi _ _).mpr hv_anc,
        fun h => hne (T.binEmbedPhi_strictMono.injective h).symm⟩
    exact hno _ ⟨hpa, T.binEmbedTree_anc_owner (env y)⟩
      ((T.binEmbedTree_label_none _).mpr (by rw [KOrderedTree.binEmbedOwner_phi]))
  · intro hown
    refine ⟨hown ▸ T.binEmbedTree_anc_owner (env y), fun z ⟨hvz, hzy⟩ hzlab => ?_⟩
    have hzown : T.binEmbedOwner z = v :=
      T.anc_antisymm (hown ▸ T.binEmbedTree_owner_anc hzy)
        (T.binEmbedOwner_phi v ▸ T.binEmbedTree_owner_anc (Relation.TransGen.to_reflTransGen hvz))
    have hz_eq := (T.binEmbedTree_label_none z).mp hzlab
    rw [hzown] at hz_eq
    exact (T'.properAnc_iff.mp hvz).2 hz_eq.symm

/-- Given a formula `inZ` testing `phi z ∈ Z` (with `z` at `none`), FO formula expressing that
`Pattern.subtree v` is a maximal valid pattern inside `Z`. -/
noncomputable def maxZoneSubOfFOM {A : Type*} {α : Type}
    (inZ : FOMFormula (hierDefLanguage 2 (Option (Option A))) (Option α)) (v : α) :
    FOMFormula (hierDefLanguage 2 (Option (Option A))) α :=
  FOMFormula.and
    (FOMFormula.all (FOMFormula.imp
      (FOMFormula.and (hdLabelFOM none none) (hdAncFOM (some v) none)) inZ))
    (FOMFormula.and
      (FOMFormula.not (FOMFormula.ex (FOMFormula.and (hdLabelFOM none none)
        (FOMFormula.and (FOMFormula.not (FOMFormula.eq none (some v)))
          (FOMFormula.and
            (FOMFormula.all (FOMFormula.imp
              (FOMFormula.and (hdLabelFOM none none) (hdAncFOM (some none) none))
              (inZ.relabel (Option.map (some : α → Option α)))))
            (FOMFormula.all (FOMFormula.imp
              (FOMFormula.and (hdLabelFOM none none) (hdAncFOM (some (some v)) none))
              (hdAncFOM (some none) none))))))))
      (FOMFormula.not (FOMFormula.ex (FOMFormula.ex (FOMFormula.and (hdLabelFOM none (some none))
        (FOMFormula.and (hdLabelFOM none none)
          (FOMFormula.and (hdProperAncFOM (some none) none)
            (FOMFormula.and
              (FOMFormula.all (FOMFormula.imp
                (FOMFormula.and (hdLabelFOM none none)
                  (FOMFormula.and (hdAncFOM (some (some none)) none)
                    (FOMFormula.not (hdAncFOM (some none) none))))
                (inZ.relabel (Option.map fun a => some (some a)))))
              (FOMFormula.all (FOMFormula.imp
                (FOMFormula.and (hdLabelFOM none none) (hdAncFOM (some (some (some v))) none))
                (FOMFormula.and (hdAncFOM (some (some none)) none)
                  (FOMFormula.not (hdAncFOM (some none) none)))))))))))))

/-- Given `inZ` testing `phi z ∈ Z`, FO formula expressing that `Pattern.context v w` is a maximal
valid pattern inside `Z`. -/
noncomputable def maxZoneCtxOfFOM {A : Type*} {α : Type}
    (inZ : FOMFormula (hierDefLanguage 2 (Option (Option A))) (Option α)) (v w : α) :
    FOMFormula (hierDefLanguage 2 (Option (Option A))) α :=
  FOMFormula.and (hdProperAncFOM v w)
    (FOMFormula.and
      (FOMFormula.all (FOMFormula.imp
        (FOMFormula.and (hdLabelFOM none none)
          (FOMFormula.and (hdAncFOM (some v) none) (FOMFormula.not (hdAncFOM (some w) none))))
        inZ))
      (FOMFormula.and
        (FOMFormula.not (FOMFormula.ex (FOMFormula.and (hdLabelFOM none none)
          (FOMFormula.and
            (FOMFormula.all (FOMFormula.imp
              (FOMFormula.and (hdLabelFOM none none) (hdAncFOM (some none) none))
              (inZ.relabel (Option.map (some : α → Option α)))))
            (FOMFormula.all (FOMFormula.imp
              (FOMFormula.and (hdLabelFOM none none)
                (FOMFormula.and (hdAncFOM (some (some v)) none)
                  (FOMFormula.not (hdAncFOM (some (some w)) none))))
              (hdAncFOM (some none) none)))))))
        (FOMFormula.not (FOMFormula.ex (FOMFormula.ex (FOMFormula.and (hdLabelFOM none (some none))
          (FOMFormula.and (hdLabelFOM none none)
            (FOMFormula.and (hdProperAncFOM (some none) none)
              (FOMFormula.and
                (FOMFormula.not (FOMFormula.and
                  (FOMFormula.eq (some none) (some (some v)))
                  (FOMFormula.eq none (some (some w)))))
                (FOMFormula.and
                  (FOMFormula.all (FOMFormula.imp
                    (FOMFormula.and (hdLabelFOM none none)
                      (FOMFormula.and (hdAncFOM (some (some none)) none)
                        (FOMFormula.not (hdAncFOM (some none) none))))
                    (inZ.relabel (Option.map fun a => some (some a)))))
                  (FOMFormula.all (FOMFormula.imp
                    (FOMFormula.and (hdLabelFOM none none)
                      (FOMFormula.and (hdAncFOM (some (some (some v))) none)
                        (FOMFormula.not (hdAncFOM (some (some (some w))) none))))
                    (FOMFormula.and (hdAncFOM (some (some none)) none)
                      (FOMFormula.not (hdAncFOM (some none) none)))))))))))))))

theorem realize_maxZoneSubOfFOM {k n : ℕ} {A : Type*} {T : KOrderedTree k A n}
    (P' : HierarchicalDef T.binEmbedTree) {α : Type}
    (inZ : FOMFormula (hierDefLanguage 2 (Option (Option A))) (Option α))
    (p' : Pattern T.binEmbedCodes.card) (v : α) (env : α → Fin T.binEmbedCodes.card)
    (v₀ : Fin n) (hv : env v = T.binEmbedPhi v₀)
    (hZ : ∀ x : Fin n,
      (inZ.Realize (inst := P'.toStructure) (Option.elim · (T.binEmbedPhi x) env)) ↔
        x ∈ T.zoneSet p') :
    (maxZoneSubOfFOM inZ v).Realize (inst := P'.toStructure) env ↔
      T.IsMaxZonePat p' (Pattern.subtree v₀) := by
  let _ := P'.toStructure
  have hphi_iff : ∀ idx, T.binEmbedTree.label idx none ↔ ∃ x : Fin n, idx = T.binEmbedPhi x :=
    fun idx => ⟨fun h => ⟨T.binEmbedOwner idx, (T.binEmbedTree_label_none idx).mp h⟩,
      fun ⟨x, h⟩ => (T.binEmbedTree_label_none idx).mpr (by rw [h, KOrderedTree.binEmbedOwner_phi])⟩
  have hrelabel1 : ∀ (u x : Fin T.binEmbedCodes.card),
      FOMFormula.Realize (inZ.relabel (Option.map (some : α → Option α)))
          (Option.elim · x (Option.elim · u env)) ↔
        inZ.Realize (Option.elim · x env) := fun u x => by
    rw [FOMFormula.realize_relabel]
    exact iff_of_eq (congrArg inZ.Realize (funext fun s => by cases s <;> rfl))
  have hrelabel2 : ∀ (u w x : Fin T.binEmbedCodes.card),
      FOMFormula.Realize (inZ.relabel (Option.map fun a => some (some a)))
          (Option.elim · x (Option.elim · w (Option.elim · u env))) ↔
        inZ.Realize (Option.elim · x env) := fun u w x => by
    rw [FOMFormula.realize_relabel]
    exact iff_of_eq (congrArg inZ.Realize (funext fun s => by cases s <;> rfl))
  unfold maxZoneSubOfFOM; rw [KOrderedTree.isMaxZonePat_iff]
  simp only [FOMFormula.realize_and, FOMFormula.realize_all, FOMFormula.realize_imp,
    FOMFormula.realize_not, FOMFormula.realize_ex, FOMFormula.realize_eq, realize_hdLabelFOM,
    realize_hdAncFOM, realize_hdProperAncFOM, hrelabel1, hrelabel2, Option.elim_some,
    Option.elim_none, hv, hphi_iff]
  constructor
  · rintro ⟨hcov, hnosub, hnoctx⟩
    refine ⟨trivial, fun x hx => (hZ x).mp (hcov (T.binEmbedPhi x) ⟨⟨x, rfl⟩,
        (T.binEmbedTree_anc_phi v₀ x).mpr hx⟩), fun r hr hrZ hsub => ?_⟩
    cases r with
    | subtree u =>
        by_contra hne
        have huv : u ≠ v₀ := fun h => hne (by rw [h])
        refine hnosub ⟨T.binEmbedPhi u, ⟨u, rfl⟩,
          fun h => huv (T.binEmbedPhi_strictMono.injective h),
          fun z ⟨⟨x, hx⟩, huz⟩ => by
            subst hx; exact (hZ x).mpr (hrZ x ((T.binEmbedTree_anc_phi u x).mp huz)),
          fun z ⟨⟨x, hx⟩, hvz⟩ => by
            subst hx
            exact (T.binEmbedTree_anc_phi u x).mpr (hsub x ((T.binEmbedTree_anc_phi v₀ x).mp hvz))⟩
    | context u w =>
        exfalso
        have hpa' : T.binEmbedTree.ProperAnc (T.binEmbedPhi u) (T.binEmbedPhi w) :=
          T.binEmbedTree.properAnc_iff.mpr ⟨(T.binEmbedTree_anc_phi u w).mpr
            (T.properAnc_iff.mp hr).1,
            fun h => (T.properAnc_iff.mp hr).2 (T.binEmbedPhi_strictMono.injective h)⟩
        refine hnoctx ⟨T.binEmbedPhi u, T.binEmbedPhi w, ⟨u, rfl⟩, ⟨w, rfl⟩, hpa',
          fun z ⟨⟨x, hx⟩, huz, hnwz⟩ => by
            subst hx
            exact (hZ x).mpr (hrZ x ⟨(T.binEmbedTree_anc_phi u x).mp huz,
              mt (T.binEmbedTree_anc_phi w x).mpr hnwz⟩),
          fun z ⟨⟨x, hx⟩, hvz⟩ => by
            subst hx
            have h := hsub x ((T.binEmbedTree_anc_phi v₀ x).mp hvz)
            exact ⟨(T.binEmbedTree_anc_phi u x).mpr h.1, mt (T.binEmbedTree_anc_phi w x).mp h.2⟩⟩
  · rintro ⟨_, hcov, hmax⟩
    refine ⟨fun z ⟨⟨x, hx⟩, hvz⟩ => by
        subst hx; exact (hZ x).mpr (hcov x ((T.binEmbedTree_anc_phi v₀ x).mp hvz)),
      fun ⟨z, ⟨u, hu⟩, hne, huZ, hsub⟩ => by
        subst hu
        have heq := hmax (.subtree u) trivial
          (fun x hux => (hZ x).mp (huZ (T.binEmbedPhi x) ⟨⟨x, rfl⟩,
            (T.binEmbedTree_anc_phi u x).mpr hux⟩))
          (fun x hvx => (T.binEmbedTree_anc_phi u x).mp
            (hsub (T.binEmbedPhi x) ⟨⟨x, rfl⟩, (T.binEmbedTree_anc_phi v₀ x).mpr hvx⟩))
        injection heq with huv; exact hne (congrArg T.binEmbedPhi huv),
      fun ⟨z₁, z₂, ⟨u, hu⟩, ⟨w, hw⟩, hpa', huwZ, hsub⟩ => by
        subst hu; subst hw
        have hpa : T.ProperAnc u w := T.properAnc_iff.mpr
          ⟨(T.binEmbedTree_anc_phi u w).mp (T.binEmbedTree.properAnc_iff.mp hpa').1,
           fun h => (T.binEmbedTree.properAnc_iff.mp hpa').2 (congrArg T.binEmbedPhi h)⟩
        have heq := hmax (.context u w) hpa
          (fun x ⟨hux, hnwx⟩ => (hZ x).mp (huwZ (T.binEmbedPhi x) ⟨⟨x, rfl⟩,
            (T.binEmbedTree_anc_phi u x).mpr hux, mt (T.binEmbedTree_anc_phi w x).mp hnwx⟩))
          (fun x hvx => by
            have h := hsub (T.binEmbedPhi x) ⟨⟨x, rfl⟩, (T.binEmbedTree_anc_phi v₀ x).mpr hvx⟩
            exact ⟨(T.binEmbedTree_anc_phi u x).mp h.1, mt (T.binEmbedTree_anc_phi w x).mpr h.2⟩)
        cases heq⟩

theorem realize_maxZoneCtxOfFOM {k n : ℕ} {A : Type*} {T : KOrderedTree k A n}
    (P' : HierarchicalDef T.binEmbedTree) {α : Type}
    (inZ : FOMFormula (hierDefLanguage 2 (Option (Option A))) (Option α))
    (p' : Pattern T.binEmbedCodes.card) (v w : α) (env : α → Fin T.binEmbedCodes.card)
    (v₀ w₀ : Fin n) (hv : env v = T.binEmbedPhi v₀) (hw : env w = T.binEmbedPhi w₀)
    (hZ : ∀ x : Fin n,
      (inZ.Realize (inst := P'.toStructure) (Option.elim · (T.binEmbedPhi x) env)) ↔
        x ∈ T.zoneSet p') :
    (maxZoneCtxOfFOM inZ v w).Realize (inst := P'.toStructure) env ↔
      T.IsMaxZonePat p' (Pattern.context v₀ w₀) := by
  let _ := P'.toStructure
  have hphi_iff : ∀ idx, T.binEmbedTree.label idx none ↔ ∃ x : Fin n, idx = T.binEmbedPhi x :=
    fun idx => ⟨fun h => ⟨T.binEmbedOwner idx, (T.binEmbedTree_label_none idx).mp h⟩,
      fun ⟨x, h⟩ => (T.binEmbedTree_label_none idx).mpr (by rw [h, KOrderedTree.binEmbedOwner_phi])⟩
  have hpa_phi : ∀ a b : Fin n,
      T.binEmbedTree.ProperAnc (T.binEmbedPhi a) (T.binEmbedPhi b) ↔ T.ProperAnc a b := by
    intro a b
    simp only [KOrderedTree.properAnc_iff, T.binEmbedTree_anc_phi]
    exact and_congr Iff.rfl ⟨fun h hab => h (congrArg T.binEmbedPhi hab),
      fun h hab => h (T.binEmbedPhi_strictMono.injective hab)⟩
  have hrelabel1 : ∀ (u x : Fin T.binEmbedCodes.card),
      FOMFormula.Realize (inZ.relabel (Option.map (some : α → Option α)))
          (Option.elim · x (Option.elim · u env)) ↔
        inZ.Realize (Option.elim · x env) := fun u x => by
    rw [FOMFormula.realize_relabel]
    exact iff_of_eq (congrArg inZ.Realize (funext fun s => by cases s <;> rfl))
  have hrelabel2 : ∀ (u₁ u₂ x : Fin T.binEmbedCodes.card),
      FOMFormula.Realize (inZ.relabel (Option.map fun a => some (some a)))
          (Option.elim · x (Option.elim · u₂ (Option.elim · u₁ env))) ↔
        inZ.Realize (Option.elim · x env) := fun u₁ u₂ x => by
    rw [FOMFormula.realize_relabel]
    exact iff_of_eq (congrArg inZ.Realize (funext fun s => by cases s <;> rfl))
  unfold maxZoneCtxOfFOM; rw [KOrderedTree.isMaxZonePat_iff]
  simp only [FOMFormula.realize_and, FOMFormula.realize_all, FOMFormula.realize_imp,
    FOMFormula.realize_not, FOMFormula.realize_ex, FOMFormula.realize_eq, realize_hdLabelFOM,
    realize_hdAncFOM, realize_hdProperAncFOM, hrelabel1, hrelabel2, Option.elim_some,
    Option.elim_none, hv, hw, hphi_iff, hpa_phi]
  constructor
  · rintro ⟨hpa, hcov, hnosub, hnoctx⟩
    refine ⟨hpa, fun x ⟨hvx, hnwx⟩ => (hZ x).mp (hcov (T.binEmbedPhi x) ⟨⟨x, rfl⟩,
        (T.binEmbedTree_anc_phi v₀ x).mpr hvx, mt (T.binEmbedTree_anc_phi w₀ x).mp hnwx⟩),
      fun r hr hrZ hsub => ?_⟩
    cases r with
    | subtree u =>
        exfalso
        refine hnosub ⟨T.binEmbedPhi u, ⟨u, rfl⟩,
          fun z ⟨⟨x, hx⟩, huz⟩ => by
            subst hx; exact (hZ x).mpr (hrZ x ((T.binEmbedTree_anc_phi u x).mp huz)),
          fun z ⟨⟨x, hx⟩, hvz, hnwz⟩ => by
            subst hx
            exact (T.binEmbedTree_anc_phi u x).mpr (hsub x ⟨(T.binEmbedTree_anc_phi v₀ x).mp hvz,
              mt (T.binEmbedTree_anc_phi w₀ x).mpr hnwz⟩)⟩
    | context u₁ u₂ =>
        by_contra hne
        refine hnoctx ⟨T.binEmbedPhi u₁, T.binEmbedPhi u₂, ⟨u₁, rfl⟩, ⟨u₂, rfl⟩,
          (hpa_phi u₁ u₂).mpr hr,
          fun ⟨h1, h2⟩ => hne (by
            rw [T.binEmbedPhi_strictMono.injective h1, T.binEmbedPhi_strictMono.injective h2]),
          fun z ⟨⟨x, hx⟩, hu1z, hnu2z⟩ => by
            subst hx
            exact (hZ x).mpr (hrZ x ⟨(T.binEmbedTree_anc_phi u₁ x).mp hu1z,
              mt (T.binEmbedTree_anc_phi u₂ x).mpr hnu2z⟩),
          fun z ⟨⟨x, hx⟩, hvz, hnwz⟩ => by
            subst hx
            have h := hsub x ⟨(T.binEmbedTree_anc_phi v₀ x).mp hvz,
              mt (T.binEmbedTree_anc_phi w₀ x).mpr hnwz⟩
            exact ⟨(T.binEmbedTree_anc_phi u₁ x).mpr h.1,
              mt (T.binEmbedTree_anc_phi u₂ x).mp h.2⟩⟩
  · rintro ⟨hpa, hcov, hmax⟩
    refine ⟨hpa, ?_, ?_, ?_⟩
    · intro z ⟨⟨x, hx⟩, hvz, hnwz⟩
      subst hx
      exact (hZ x).mpr (hcov x ⟨(T.binEmbedTree_anc_phi v₀ x).mp hvz,
        mt (T.binEmbedTree_anc_phi w₀ x).mpr hnwz⟩)
    · rintro ⟨z, ⟨u, hu⟩, huZ, hsub⟩
      subst hu
      have heq := hmax (.subtree u) trivial
        (fun x hux => (hZ x).mp (huZ (T.binEmbedPhi x) ⟨⟨x, rfl⟩,
          (T.binEmbedTree_anc_phi u x).mpr hux⟩))
        (fun x ⟨hvx, hnwx⟩ => (T.binEmbedTree_anc_phi u x).mp (hsub (T.binEmbedPhi x) ⟨⟨x, rfl⟩,
          (T.binEmbedTree_anc_phi v₀ x).mpr hvx, mt (T.binEmbedTree_anc_phi w₀ x).mp hnwx⟩))
      cases heq
    · rintro ⟨z₁, z₂, ⟨u₁, hu1⟩, ⟨u₂, hu2⟩, hpa', hne, huZ, hsub⟩
      subst hu1; subst hu2
      have heq := hmax (.context u₁ u₂) ((hpa_phi u₁ u₂).mp hpa')
        (fun x ⟨hu1x, hnu2x⟩ => (hZ x).mp (huZ (T.binEmbedPhi x) ⟨⟨x, rfl⟩,
          (T.binEmbedTree_anc_phi u₁ x).mpr hu1x, mt (T.binEmbedTree_anc_phi u₂ x).mp hnu2x⟩))
        (fun x ⟨hvx, hnwx⟩ => by
          have h := hsub (T.binEmbedPhi x) ⟨⟨x, rfl⟩,
            (T.binEmbedTree_anc_phi v₀ x).mpr hvx, mt (T.binEmbedTree_anc_phi w₀ x).mp hnwx⟩
          exact ⟨(T.binEmbedTree_anc_phi u₁ x).mp h.1, mt (T.binEmbedTree_anc_phi u₂ x).mpr h.2⟩)
      injection heq with h1 h2
      exact hne ⟨congrArg T.binEmbedPhi h1, congrArg T.binEmbedPhi h2⟩

/-- 1-dimensional FO interpretation pulling back a hierarchical definition `(T.binEmbedTree, P')`
to `(T, T.zoneHierDef P')`. -/
noncomputable def zonePullbackInterp (k : ℕ) (A : Type*) :
    FOMInterp (hierDefLanguage 2 (Option (Option A))) (hierDefLanguage k A) 1 where
  domain := hdLabelFOM none 0
  rel := fun {_} R => match R with
    | .edge i => FOMFormula.ex (FOMFormula.and
        (hdRightWalkFOM i.val (some (0, 0)) none)
        (hdEdgeFOM 0 none (some (1, 0))))
    | .label a => hdLabelFOM (some (some a)) (0, 0)
    | .anc => hdAncFOM (0, 0) (1, 0)
    | .subPat => FOMFormula.or
        (FOMFormula.ex (FOMFormula.and (hdSubPatFOM none)
          (maxZoneSubOfFOM (hdAncFOM (some none) none) (some (0, 0)))))
        (FOMFormula.ex (FOMFormula.ex (FOMFormula.and (hdCtxPatFOM (some none) none)
          (maxZoneSubOfFOM
            (FOMFormula.and (hdAncFOM (some (some none)) none)
              (FOMFormula.and (FOMFormula.not (hdAncFOM (some none) none))
                (FOMFormula.not (sameZoneFOM none (some none)))))
            (some (some (0, 0)))))))
    | .ctxPat => FOMFormula.or
        (FOMFormula.ex (FOMFormula.and (hdSubPatFOM none)
          (maxZoneCtxOfFOM (hdAncFOM (some none) none) (some (0, 0)) (some (1, 0)))))
        (FOMFormula.ex (FOMFormula.ex (FOMFormula.and (hdCtxPatFOM (some none) none)
          (maxZoneCtxOfFOM
            (FOMFormula.and (hdAncFOM (some (some none)) none)
              (FOMFormula.and (FOMFormula.not (hdAncFOM (some none) none))
                (FOMFormula.not (sameZoneFOM none (some none)))))
            (some (some (0, 0))) (some (some (1, 0)))))))

theorem zonePullbackInterp_map {k n : ℕ} {A : Type*} (T : KOrderedTree k A n)
    (P' : HierarchicalDef T.binEmbedTree) :
    ∃ hpos : 0 < (zonePullbackInterp k A).card P'.toOrderedStruct,
      (zonePullbackInterp k A).mapOfPos P'.toOrderedStruct hpos =
        (T.zoneHierDef P').toOrderedStruct := by
  let _ : (hierDefLanguage 2 (Option (Option A))).Structure (Fin T.binEmbedCodes.card) :=
    P'.toStructure
  obtain ⟨hc, hunr⟩ := FOMInterp.unrank_eq_of_strictMono (I := zonePullbackInterp k A)
    (M := P'.toOrderedStruct) (fun v _ => T.binEmbedPhi v)
    (fun v => by
      change T.binEmbedTree.label (T.binEmbedPhi v) none
      exact (T.binEmbedTree_label_none _).mpr (by rw [KOrderedTree.binEmbedOwner_phi]))
    (fun x hx => by
      have h0 : x 0 = T.binEmbedPhi (T.binEmbedOwner (x 0)) :=
        (T.binEmbedTree_label_none (x 0)).mp hx
      refine ⟨T.binEmbedOwner (x 0), funext fun j => ?_⟩
      exact h0.symm.trans (congrArg x (Subsingleton.elim 0 j)))
    (fun a b hab => by
      change lexRank (n := T.binEmbedCodes.card) (fun _ : Fin 1 => T.binEmbedPhi a) <
        lexRank (n := T.binEmbedCodes.card) (fun _ : Fin 1 => T.binEmbedPhi b)
      rw [lexRank_apply, lexRank_apply]
      simp only [Fin.sum_univ_one, Fin.rev_zero, Fin.val_last, pow_zero, mul_one]
      exact T.binEmbedPhi_strictMono hab)
  have hc' : (zonePullbackInterp k A).card P'.toOrderedStruct = n := hc
  refine ⟨hc'.symm ▸ T.size_pos, OrderedStruct.ext hc' fun {r} R x => ?_⟩
  let env : Fin r × Fin 1 → Fin T.binEmbedCodes.card :=
    fun p => (zonePullbackInterp k A).unrank P'.toOrderedStruct (x p.1) p.2
  have hux : ∀ p : Fin r, env (p, 0) = T.binEmbedPhi (Fin.cast hc' (x p)) :=
    fun p => congrFun (hunr (x p)) 0
  cases R with
  | edge i =>
      change ((zonePullbackInterp k A).rel (HierDefRel.edge i)).Realize env ↔
        T.succ (Fin.cast hc' (x 0)) i = some (Fin.cast hc' (x 1))
      rw [T.binEmbedTree_succ_phi_iff]
      simp only [zonePullbackInterp, FOMFormula.realize_ex, FOMFormula.realize_and,
        realize_hdRightWalkFOM, realize_hdEdgeFOM, Option.elim_some, Option.elim_none, hux]
  | label a =>
      change ((zonePullbackInterp k A).rel (HierDefRel.label a)).Realize env ↔
        T.label (Fin.cast hc' (x 0)) a
      simp only [zonePullbackInterp, realize_hdLabelFOM, hux, T.binEmbedTree_label_some_some]
  | anc =>
      change ((zonePullbackInterp k A).rel HierDefRel.anc).Realize env ↔
        T.Anc (Fin.cast hc' (x 0)) (Fin.cast hc' (x 1))
      simp only [zonePullbackInterp, realize_hdAncFOM, hux, T.binEmbedTree_anc_phi]
  | subPat =>
      change ((zonePullbackInterp k A).rel HierDefRel.subPat).Realize env ↔
        Pattern.subtree (Fin.cast hc' (x 0)) ∈ (T.zoneHierDef P').patterns
      rw [T.zoneHierDef_patterns, Finset.mem_biUnion]
      simp only [zonePullbackInterp, FOMFormula.realize_or, FOMFormula.realize_ex,
        FOMFormula.realize_and, realize_hdSubPatFOM, realize_hdCtxPatFOM, Option.elim_some,
        Option.elim_none, T.mem_zoneSubpats]
      constructor
      · rintro (⟨r', hr', hmax⟩ | ⟨r', w', hrw', hmax⟩)
        · refine ⟨.subtree r', hr', (realize_maxZoneSubOfFOM P' _ (.subtree r') (some (0, 0))
              (Option.elim · r' env) (Fin.cast hc' (x 0)) (by simpa using hux 0) fun z => ?_).mp
              hmax⟩
          simp only [realize_hdAncFOM, Option.elim_some, Option.elim_none]
          rw [T.mem_zoneSet_iff (p' := .subtree r') trivial]
          simp [Pattern.covers_subtree]
        · refine ⟨.context r' w', hrw', (realize_maxZoneSubOfFOM P' _ (.context r' w')
              (some (some (0, 0))) (Option.elim · w' (Option.elim · r' env)) (Fin.cast hc' (x 0))
              (by simpa using hux 0) fun z => ?_).mp hmax⟩
          rw [FOMFormula.realize_and, FOMFormula.realize_and, FOMFormula.realize_not,
            FOMFormula.realize_not, realize_hdAncFOM, realize_hdAncFOM,
            realize_sameZoneFOM P' none (some none) _ z rfl]
          simp only [Option.elim_some, Option.elim_none]
          rw [T.mem_zoneSet_iff (P'.all_valid _ hrw')]
          simp [Pattern.covers_context, Pattern.root_context, and_assoc]
      · rintro ⟨p', hp', hmax⟩
        cases p' with
        | subtree r' =>
            left
            refine ⟨r', hp', (realize_maxZoneSubOfFOM P' _ (.subtree r') (some (0, 0))
              (Option.elim · r' env) (Fin.cast hc' (x 0)) (by simpa using hux 0) fun z => ?_).mpr
              hmax⟩
            simp only [realize_hdAncFOM, Option.elim_some, Option.elim_none]
            rw [T.mem_zoneSet_iff (p' := .subtree r') trivial]; simp [Pattern.covers_subtree]
        | context r' w' =>
            right
            refine ⟨r', w', hp', (realize_maxZoneSubOfFOM P' _ (.context r' w')
              (some (some (0, 0))) (Option.elim · w' (Option.elim · r' env)) (Fin.cast hc' (x 0))
              (by simpa using hux 0) fun z => ?_).mpr hmax⟩
            rw [FOMFormula.realize_and, FOMFormula.realize_and, FOMFormula.realize_not,
              FOMFormula.realize_not, realize_hdAncFOM, realize_hdAncFOM,
              realize_sameZoneFOM P' none (some none) _ z rfl]
            simp only [Option.elim_some, Option.elim_none]
            rw [T.mem_zoneSet_iff (P'.all_valid _ hp')]
            simp [Pattern.covers_context, Pattern.root_context, and_assoc]
  | ctxPat =>
      change ((zonePullbackInterp k A).rel HierDefRel.ctxPat).Realize env ↔
        Pattern.context (Fin.cast hc' (x 0)) (Fin.cast hc' (x 1)) ∈ (T.zoneHierDef P').patterns
      rw [T.zoneHierDef_patterns, Finset.mem_biUnion]
      simp only [zonePullbackInterp, FOMFormula.realize_or, FOMFormula.realize_ex,
        FOMFormula.realize_and, realize_hdSubPatFOM, realize_hdCtxPatFOM, Option.elim_some,
        Option.elim_none, T.mem_zoneSubpats]
      constructor
      · rintro (⟨r', hr', hmax⟩ | ⟨r', w', hrw', hmax⟩)
        · refine ⟨.subtree r', hr', (realize_maxZoneCtxOfFOM P' _ (.subtree r') (some (0, 0))
              (some (1, 0)) (Option.elim · r' env) (Fin.cast hc' (x 0)) (Fin.cast hc' (x 1))
              (by simpa using hux 0) (by simpa using hux 1) fun z => ?_).mp hmax⟩
          simp only [realize_hdAncFOM, Option.elim_some, Option.elim_none]
          rw [T.mem_zoneSet_iff (p' := .subtree r') trivial]; simp [Pattern.covers_subtree]
        · refine ⟨.context r' w', hrw', (realize_maxZoneCtxOfFOM P' _ (.context r' w')
              (some (some (0, 0))) (some (some (1, 0))) (Option.elim · w' (Option.elim · r' env))
              (Fin.cast hc' (x 0)) (Fin.cast hc' (x 1))
              (by simpa using hux 0) (by simpa using hux 1) fun z => ?_).mp hmax⟩
          rw [FOMFormula.realize_and, FOMFormula.realize_and, FOMFormula.realize_not,
            FOMFormula.realize_not, realize_hdAncFOM, realize_hdAncFOM,
            realize_sameZoneFOM P' none (some none) _ z rfl]
          simp only [Option.elim_some, Option.elim_none]
          rw [T.mem_zoneSet_iff (P'.all_valid _ hrw')]
          simp [Pattern.covers_context, Pattern.root_context, and_assoc]
      · rintro ⟨p', hp', hmax⟩
        cases p' with
        | subtree r' =>
            left
            refine ⟨r', hp', (realize_maxZoneCtxOfFOM P' _ (.subtree r') (some (0, 0))
              (some (1, 0)) (Option.elim · r' env) (Fin.cast hc' (x 0)) (Fin.cast hc' (x 1))
              (by simpa using hux 0) (by simpa using hux 1) fun z => ?_).mpr hmax⟩
            simp only [realize_hdAncFOM, Option.elim_some, Option.elim_none]
            rw [T.mem_zoneSet_iff (p' := .subtree r') trivial]; simp [Pattern.covers_subtree]
        | context r' w' =>
            right
            refine ⟨r', w', hp', (realize_maxZoneCtxOfFOM P' _ (.context r' w')
              (some (some (0, 0))) (some (some (1, 0))) (Option.elim · w' (Option.elim · r' env))
              (Fin.cast hc' (x 0)) (Fin.cast hc' (x 1))
              (by simpa using hux 0) (by simpa using hux 1) fun z => ?_).mpr hmax⟩
            rw [FOMFormula.realize_and, FOMFormula.realize_and, FOMFormula.realize_not,
              FOMFormula.realize_not, realize_hdAncFOM, realize_hdAncFOM,
              realize_sameZoneFOM P' none (some none) _ z rfl]
            simp only [Option.elim_some, Option.elim_none]
            rw [T.mem_zoneSet_iff (P'.all_valid _ hp')]
            simp [Pattern.covers_context, Pattern.root_context, and_assoc]

/-! ### Proposition 4.5 (`prop:hierarchical-def-arb`) -/

/-- Canonical small hierarchical definition of an arbitrary `k`-ordered tree `T` of size `n`:
uses `singletonHierDef` when `n = 1` and `zoneHierDef (smallHierDef T.binEmbedTree)` otherwise. -/
noncomputable def KOrderedTree.arbSmallHierDef {k n : ℕ} {A : Type*} [Fintype A]
    (T : KOrderedTree k A n) : HierarchicalDef T :=
  if n = 1 then T.singletonHierDef
  else T.zoneHierDef
    (T.binEmbedTree.smallHierDef T.binEmbedTree_isFullBinary
      (KOrderedTree.critParam_pos (Option (Option A)) T.binEmbedCodes.card))

/-- Quantitative bounds for `T.arbSmallHierDef`: depth `O(log n)`, width `≤ 15 * (2k + 2)`, and
`O(n / log n)` inequivalent patterns. -/
theorem KOrderedTree.arbSmallHierDef_bounds {k n : ℕ} {A : Type*} [Fintype A]
    (T : KOrderedTree k A n) :
    T.arbSmallHierDef.depth ≤ 3 * Nat.log 2 n + 3 * (Nat.log 2 (2 * k + 1) + 1) + 4 ∧
    T.arbSmallHierDef.width ≤ 15 * (2 * k + 2) ∧
    T.arbSmallHierDef.inequivCount ≤
      2 * (2 * k + 1) ^ 2 * (36 * KOrderedTree.patCodeBits (Option (Option A)) + 16) *
        (n / max 1 (Nat.log 2 n)) := by
  by_cases hn1 : n = 1
  · simp only [KOrderedTree.arbSmallHierDef, hn1, ↓reduceIte]
    obtain ⟨hd, hw, hi⟩ := T.singletonHierDef_bounds hn1
    have hq : 1 / max 1 (Nat.log 2 1) = 1 := by decide
    have hpos_c : 1 ≤ 2 * (2 * k + 1) ^ 2 *
        (36 * KOrderedTree.patCodeBits (Option (Option A)) + 16) := by
      have : 1 ≤ (2 * k + 1) ^ 2 := Nat.one_le_pow 2 _ (by omega)
      nlinarith
    rw [hd, hw, hq, mul_one]
    exact ⟨by omega, by nlinarith, hi.trans hpos_c⟩
  · simp only [KOrderedTree.arbSmallHierDef, hn1, ↓reduceIte]
    set T' := T.binEmbedTree
    set P' := T'.smallHierDef T.binEmbedTree_isFullBinary
      (KOrderedTree.critParam_pos (Option (Option A)) T.binEmbedCodes.card)
    obtain ⟨hd', hw', hi'⟩ := T'.smallHierDef_bounds T.binEmbedTree_isFullBinary
    obtain ⟨hN_ge, hN_le⟩ := T.binEmbedCodes_card_bounds
    have hlog_ub : Nat.log 2 T.binEmbedCodes.card ≤ Nat.log 2 n + Nat.log 2 (2 * k + 1) + 1 := by
      have h1 : T.binEmbedCodes.card < 2 ^ (Nat.log 2 n + 1 + (Nat.log 2 (2 * k + 1) + 1)) := by
        rw [pow_add]
        have ha : n < 2 ^ (Nat.log 2 n + 1) := Nat.lt_pow_succ_log_self (by decide) n
        have hb : 2 * k + 1 < 2 ^ (Nat.log 2 (2 * k + 1) + 1) :=
          Nat.lt_pow_succ_log_self (by decide) (2 * k + 1)
        calc T.binEmbedCodes.card ≤ (2 * k + 1) * n := hN_le
          _ = n * (2 * k + 1) := mul_comm _ _
          _ < 2 ^ (Nat.log 2 n + 1) * 2 ^ (Nat.log 2 (2 * k + 1) + 1) :=
              Nat.mul_lt_mul_of_lt_of_lt ha hb
      have hlt := Nat.log_lt_of_lt_pow (by have := T.size_pos; omega) h1
      omega
    have hd : (T.zoneHierDef P').depth ≤ 3 * Nat.log 2 n + 3 * (Nat.log 2 (2 * k + 1) + 1) + 4 := by
      have hle : (T.zoneHierDef P').depth ≤ 3 * Nat.log 2 T.binEmbedCodes.card + 4 :=
        (T.zoneHierDef_depth_le P').trans hd'
      omega
    have hw : (T.zoneHierDef P').width ≤ 15 * (2 * k + 2) := by
      have h1 := T.zoneHierDef_width_le P'
      nlinarith
    have hi : (T.zoneHierDef P').inequivCount ≤
        2 * (2 * k + 1) ^ 2 * (36 * KOrderedTree.patCodeBits (Option (Option A)) + 16) *
          (n / max 1 (Nat.log 2 n)) := by
      have h1 := T.zoneHierDef_inequivCount_le P'
      have hlog_mono : max 1 (Nat.log 2 n) ≤ max 1 (Nat.log 2 T.binEmbedCodes.card) :=
        max_le_max le_rfl (Nat.log_mono_right hN_ge)
      have hdiv1 : T.binEmbedCodes.card / max 1 (Nat.log 2 T.binEmbedCodes.card) ≤
          (2 * k + 1) * n / max 1 (Nat.log 2 n) :=
        (Nat.div_le_div_right hN_le).trans (Nat.div_le_div_left hlog_mono (by omega))
      have hlog_le_n : max 1 (Nat.log 2 n) ≤ n := by
        have := Nat.log_lt_self 2 (by have := T.size_pos; omega : n ≠ 0); omega
      have hq_pos : 1 ≤ n / max 1 (Nat.log 2 n) :=
        (Nat.le_div_iff_mul_le (by omega)).mpr (by simpa using hlog_le_n)
      have hdiv2 : (2 * k + 1) * n / max 1 (Nat.log 2 n) ≤
          2 * (2 * k + 1) * (n / max 1 (Nat.log 2 n)) := by
        have hmod := Nat.div_add_mod n (max 1 (Nat.log 2 n))
        have hlt := Nat.mod_lt n (by omega : 0 < max 1 (Nat.log 2 n))
        have hmul : (2 * k + 1) * n <
            (2 * (2 * k + 1) * (n / max 1 (Nat.log 2 n)) + 1) * max 1 (Nat.log 2 n) := by
          have : (2 * k + 1) * (n / max 1 (Nat.log 2 n) + 1) ≤
              2 * (2 * k + 1) * (n / max 1 (Nat.log 2 n)) := by nlinarith
          nlinarith
        have hlt' : (2 * k + 1) * n / max 1 (Nat.log 2 n) <
            2 * (2 * k + 1) * (n / max 1 (Nat.log 2 n)) + 1 :=
          (Nat.div_lt_iff_lt_mul (by omega)).mpr hmul
        exact Nat.lt_succ_iff.mp hlt'
      have hdiv_all : T.binEmbedCodes.card / max 1 (Nat.log 2 T.binEmbedCodes.card) ≤
          2 * (2 * k + 1) * (n / max 1 (Nat.log 2 n)) := hdiv1.trans hdiv2
      set C' := 36 * KOrderedTree.patCodeBits (Option (Option A)) + 16
      have hstep1 : P'.inequivCount ≤ C' * (2 * (2 * k + 1) * (n / max 1 (Nat.log 2 n))) :=
        hi'.trans (Nat.mul_le_mul_left C' hdiv_all)
      have hstep2 : (2 * k + 1) * P'.inequivCount ≤
          (2 * k + 1) * (C' * (2 * (2 * k + 1) * (n / max 1 (Nat.log 2 n)))) :=
        Nat.mul_le_mul_left _ hstep1
      have hring : (2 * k + 1) * (C' * (2 * (2 * k + 1) * (n / max 1 (Nat.log 2 n)))) =
          2 * (2 * k + 1) ^ 2 * C' * (n / max 1 (Nat.log 2 n)) := by ring
      exact h1.trans (hring ▸ hstep2)
    exact ⟨hd, hw, hi⟩

/-- **Proposition 4.5 (`prop:hierarchical-def-arb`)**: For every `k : ℕ` and finite label alphabet
`A`, there is an FOM-computable function mapping every `k`-ordered tree `T` of size `n` to a
hierarchical definition `(T, P)` of constant width (`≤ 15 * (2k + 2)`), depth `O(log n)`, and
`O(n / log n)` inequivalent patterns. -/
theorem smallHierDef_arb_fomComputable (k : ℕ) (A : Type*) [Fintype A] :
    FOMComputableOn
      (fun M : OrderedStruct (treeAncLanguage k A) =>
        ∃ T : KOrderedTree k A M.size, M = T.toAncOrderedStruct)
      (fun _M hM => (Classical.choose hM).arbSmallHierDef.toOrderedStruct) ∧
    (∃ C_d C_w C_s : ℕ, ∀ {n : ℕ} (T : KOrderedTree k A n),
      T.arbSmallHierDef.depth ≤ C_d * (Nat.log 2 n + 1) ∧
      T.arbSmallHierDef.width ≤ C_w ∧
      T.arbSmallHierDef.inequivCount ≤ C_s * (n / max 1 (Nat.log 2 n))) := by
  -- Step 1: FOM-computability on `n ≥ 2` by composing `zonePullback ∘ smallHierDef ∘ binEmbed`
  let P_ge2 : OrderedStruct (treeAncLanguage k A) → Prop :=
    fun M => 2 ≤ M.size ∧ ∃ T : KOrderedTree k A M.size, M = T.toAncOrderedStruct
  have h1 : FOMComputableOn P_ge2
      (fun _M hM => (Classical.choose hM.2).binEmbedTree.toAncOrderedStruct) :=
    FOMComputableOn.of_interp (binEmbedInterp k A)
      (fun M hM => by
        have hMeq := Classical.choose_spec hM.2
        rw [hMeq]; exact (binEmbedInterp_map (Classical.choose hM.2) hM.1).1)
      (fun M hM => by
        have hMeq := Classical.choose_spec hM.2
        obtain ⟨hpos', hmap'⟩ := binEmbedInterp_map (Classical.choose hM.2) hM.1
        have hcast : ∀ {M₁ M₂ : OrderedStruct (treeAncLanguage k A)} (h : M₁ = M₂)
            (h1 : 0 < (binEmbedInterp k A).card M₁) (h2 : 0 < (binEmbedInterp k A).card M₂),
            (binEmbedInterp k A).mapOfPos M₁ h1 = (binEmbedInterp k A).mapOfPos M₂ h2 := by
          rintro _ _ rfl _ _; rfl
        exact (hcast hMeq _ hpos').trans hmap')
  let Q_bin : OrderedStruct (treeAncLanguage 2 (Option (Option A))) → Prop :=
    fun N => ∃ (T' : KOrderedTree 2 (Option (Option A)) N.size) (_ : T'.IsFullBinary),
      N = T'.toAncOrderedStruct
  have h12 : FOMComputableOn P_ge2 (fun M hM =>
      let T := Classical.choose hM.2
      (T.binEmbedTree.smallHierDef T.binEmbedTree_isFullBinary
        (KOrderedTree.critParam_pos
          (Option (Option A)) T.binEmbedCodes.card)).toOrderedStruct) := by
    have hcomp := h1.comp (Q := Q_bin)
      (fun M hM => ⟨(Classical.choose hM.2).binEmbedTree,
        (Classical.choose hM.2).binEmbedTree_isFullBinary, rfl⟩)
      (smallHierDef_binary_fomComputable (Option (Option A))).1
    obtain ⟨d, I, hI, hmap⟩ := hcomp
    refine ⟨d, I, hI, fun M hM => (hmap M hM).trans ?_⟩
    -- Uniqueness of `KOrderedTree` from `toAncOrderedStruct` equality
    let N := (Classical.choose hM.2).binEmbedTree.toAncOrderedStruct
    have hN : Q_bin N := ⟨(Classical.choose hM.2).binEmbedTree,
      (Classical.choose hM.2).binEmbedTree_isFullBinary, rfl⟩
    have hTeq : Classical.choose hN = (Classical.choose hM.2).binEmbedTree := by
      have hst := Classical.choose_spec (Classical.choose_spec hN)
      exact KOrderedTree.eq_of_toAncOrderedStruct_eq hst.symm
    have hcongr : ∀ {T₁ T₂ : KOrderedTree 2 (Option (Option A)) N.size} (h : T₁ = T₂)
        (hf1 : T₁.IsFullBinary) (hf2 : T₂.IsFullBinary),
        (T₁.smallHierDef hf1
          (KOrderedTree.critParam_pos (Option (Option A)) N.size)).toOrderedStruct =
        (T₂.smallHierDef hf2
          (KOrderedTree.critParam_pos (Option (Option A)) N.size)).toOrderedStruct := by
      rintro _ _ rfl _ _; rfl
    exact hcongr hTeq _ _
  -- Step 2: Compose with `zonePullbackInterp` on `n ≥ 2`
  let Q_hd : OrderedStruct (hierDefLanguage 2 (Option (Option A))) → Prop :=
    fun N => ∃ (n' : ℕ) (T : KOrderedTree k A n') (P' : HierarchicalDef T.binEmbedTree),
      N = P'.toOrderedStruct
  have hpull : FOMComputableOn Q_hd (fun _N hN =>
      let T := Classical.choose (Classical.choose_spec hN)
      let P' := Classical.choose (Classical.choose_spec (Classical.choose_spec hN))
      (T.zoneHierDef P').toOrderedStruct) :=
    FOMComputableOn.of_interp (zonePullbackInterp k A)
      (fun N hN => by
        have hNeq := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec hN))
        rw [hNeq]
        exact (zonePullbackInterp_map (Classical.choose (Classical.choose_spec hN))
          (Classical.choose (Classical.choose_spec (Classical.choose_spec hN)))).1)
      (fun N hN => by
        have hNeq := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec hN))
        obtain ⟨hpos', hmap'⟩ :=
          zonePullbackInterp_map (Classical.choose (Classical.choose_spec hN))
            (Classical.choose (Classical.choose_spec (Classical.choose_spec hN)))
        have hcast : ∀ {N₁ N₂ : OrderedStruct (hierDefLanguage 2 (Option (Option A)))} (h : N₁ = N₂)
            (h1 : 0 < (zonePullbackInterp k A).card N₁) (h2 : 0 < (zonePullbackInterp k A).card N₂),
            (zonePullbackInterp k A).mapOfPos N₁ h1 = (zonePullbackInterp k A).mapOfPos N₂ h2 := by
          rintro _ _ rfl _ _; rfl
        exact (hcast hNeq _ hpos').trans hmap')
  have hge2 : FOMComputableOn P_ge2 (fun _M hM =>
      (Classical.choose hM.2).arbSmallHierDef.toOrderedStruct) := by
    obtain ⟨d, I, hI, hmap⟩ := h12.comp (Q := Q_hd)
      (fun M hM => ⟨M.size, Classical.choose hM.2, _, rfl⟩) hpull
    refine ⟨d, I, hI, fun M hM => (hmap M hM).trans ?_⟩
    -- Both sides evaluate `zonePullbackInterp` on the same `P'.toOrderedStruct`
    have hn1 : M.size ≠ 1 := by have := hM.1; omega
    set T := Classical.choose hM.2
    set P' := T.binEmbedTree.smallHierDef T.binEmbedTree_isFullBinary
      (KOrderedTree.critParam_pos (Option (Option A)) T.binEmbedCodes.card)
    have hNeq := Classical.choose_spec (Classical.choose_spec
      (Classical.choose_spec (⟨M.size, T, P', rfl⟩ : Q_hd P'.toOrderedStruct)))
    obtain ⟨hpos1, hmap1⟩ := zonePullbackInterp_map
      (Classical.choose (Classical.choose_spec (⟨M.size, T, P', rfl⟩ : Q_hd P'.toOrderedStruct)))
      (Classical.choose (Classical.choose_spec (Classical.choose_spec
        (⟨M.size, T, P', rfl⟩ : Q_hd P'.toOrderedStruct))))
    obtain ⟨hpos2, hmap2⟩ := zonePullbackInterp_map T P'
    have hcast : ∀ {N₁ N₂ : OrderedStruct (hierDefLanguage 2 (Option (Option A)))} (h : N₁ = N₂)
        (h1 : 0 < (zonePullbackInterp k A).card N₁) (h2 : 0 < (zonePullbackInterp k A).card N₂),
        (zonePullbackInterp k A).mapOfPos N₁ h1 = (zonePullbackInterp k A).mapOfPos N₂ h2 := by
      rintro _ _ rfl _ _; rfl
    have heq_struct : ((Classical.choose (Classical.choose_spec
          (⟨M.size, T, P', rfl⟩ : Q_hd P'.toOrderedStruct))).zoneHierDef
        (Classical.choose (Classical.choose_spec (Classical.choose_spec
          (⟨M.size, T, P', rfl⟩ : Q_hd P'.toOrderedStruct))))).toOrderedStruct =
        (T.zoneHierDef P').toOrderedStruct :=
      hmap1.symm.trans ((hcast hNeq.symm hpos1 hpos2).trans hmap2)
    simpa only [KOrderedTree.arbSmallHierDef, hn1, ↓reduceIte] using heq_struct
  -- Step 3: Merge `n = 1` and `n ≥ 2` into one FOM interpretation!
  obtain ⟨d, I₂, hI₂, hmap₂⟩ := hge2
  let I₂' : FOMInterp (treeAncLanguage k A) (hierDefLanguage k A) (d + 1) :=
    { domain := FOMFormula.and (I₂.domain.relabel Fin.castSucc) (FOMFormula.isZero (Fin.last d))
      rel := fun {_} R => (I₂.rel R).relabel fun p => (p.1, Fin.castSucc p.2) }
  have hI₂'_map : ∀ (M : OrderedStruct (treeAncLanguage k A)) (hM : P_ge2 M),
      ∃ hpos : 0 < I₂'.card M, I₂'.mapOfPos M hpos = I₂.map hI₂ M := by
    intro M _
    let _ := M.input
    let pad : (Fin d → Fin M.size) → (Fin (d + 1) → Fin M.size) := fun x =>
      Fin.snoc x ⟨0, M.size_pos⟩
    have hdom_pad : ∀ y : Fin (d + 1) → Fin M.size,
        I₂'.domain.Realize y ↔ I₂.domain.Realize (y ∘ Fin.castSucc) ∧ (y (Fin.last d)).val = 0 := by
      intro y
      simp [I₂', FOMFormula.realize_and, FOMFormula.realize_relabel, FOMFormula.realize_isZero]
    obtain ⟨hc, hunr⟩ := FOMInterp.unrank_eq_of_strictMono (I := I₂') (M := M)
      (fun i => pad (I₂.unrank M i))
      (fun i => (hdom_pad _).mpr ⟨by
          convert I₂.realize_domain_unrank i using 1
          funext j; simp [pad],
        by simp [pad]⟩)
      (fun y hy => by
        obtain ⟨hyI, hylast⟩ := (hdom_pad y).mp hy
        obtain ⟨i, hi⟩ := I₂.exists_unrank_eq hyI
        refine ⟨i, funext fun j => ?_⟩
        refine Fin.lastCases ?_ (fun j' => ?_) j
        · simp [pad, Fin.ext_iff, hylast]
        · simp [pad, congrFun hi j'])
      (fun a b hab => by
        have hlt := I₂.strictMono_lexRank_unrank hab
        rw [lexRank_lt_iff] at hlt ⊢
        obtain ⟨j, hjlt, hprev⟩ := hlt
        refine ⟨Fin.castSucc j, by simpa [pad] using hjlt, fun c hc => ?_⟩
        have hc' : c.val < d := lt_trans hc j.isLt
        have hce : c = Fin.castSucc ⟨c.val, hc'⟩ := Fin.ext rfl
        have h1 := hprev ⟨c.val, hc'⟩ hc
        dsimp only [pad]
        rw [hce, Fin.snoc_castSucc, Fin.snoc_castSucc]
        exact h1)
    refine ⟨hc.symm ▸ hI₂ M, OrderedStruct.ext hc fun {r} R x => ?_⟩
    change FOMFormula.Realize ((I₂.rel R).relabel fun p : Fin r × Fin d => (p.1, Fin.castSucc p.2))
        (fun p => I₂'.unrank M (x p.1) p.2) ↔
      (I₂.rel R).Realize (fun p => I₂.unrank M (Fin.cast hc (x p.1)) p.2)
    rw [FOMFormula.realize_relabel]
    exact iff_of_eq (congrArg (I₂.rel R).Realize (funext fun ⟨a, b⟩ =>
      (congrFun (hunr (x a)) b.castSucc).trans (by simp [pad])))
  let Iall := mergeSizeOneInterp (Nat.succ_pos d) (singletonHierDefInterp k A) I₂'
  refine ⟨FOMComputableOn.of_interp Iall (fun M hM => ?_) (fun M hM => ?_),
    3 * (Nat.log 2 (2 * k + 1) + 1) + 7, 15 * (2 * k + 2),
    2 * (2 * k + 1) ^ 2 * (36 * KOrderedTree.patCodeBits (Option (Option A)) + 16), fun T => ?_⟩
  · by_cases h1 : M.size = 1
    · have hMeq := Classical.choose_spec hM
      exact (mergeSizeOneInterp_size_one (Nat.succ_pos d) (singletonHierDefInterp k A) I₂' M h1
        (hMeq ▸ (singletonHierDefInterp_map (Classical.choose hM)).1)).1
    · have h2 : 2 ≤ M.size := by have := M.size_pos; omega
      exact (mergeSizeOneInterp_ge_two (Nat.succ_pos d) (singletonHierDefInterp k A) I₂' M h2
        (hI₂'_map M ⟨h2, hM⟩).1).1
  · by_cases h1 : M.size = 1
    · have hMeq := Classical.choose_spec hM
      obtain ⟨hpos1, hmap1⟩ := singletonHierDefInterp_map (Classical.choose hM)
      have hcast1 : ∀ {M₁ M₂ : OrderedStruct (treeAncLanguage k A)} (h : M₁ = M₂)
          (ha : 0 < (singletonHierDefInterp k A).card M₁)
          (hb : 0 < (singletonHierDefInterp k A).card M₂),
          (singletonHierDefInterp k A).mapOfPos M₁ ha =
            (singletonHierDefInterp k A).mapOfPos M₂ hb := by rintro _ _ rfl _ _; rfl
      obtain ⟨hpos_m, hmap_m⟩ := mergeSizeOneInterp_size_one (Nat.succ_pos d)
        (singletonHierDefInterp k A) I₂' M h1 (hMeq ▸ hpos1)
      have hEq := hmap_m.trans ((hcast1 hMeq _ hpos1).trans hmap1)
      simpa only [KOrderedTree.arbSmallHierDef, h1, ↓reduceIte] using hEq
    · have h2 : 2 ≤ M.size := by have := M.size_pos; omega
      obtain ⟨hpos2, hmap2⟩ := hI₂'_map M ⟨h2, hM⟩
      obtain ⟨hpos_m, hmap_m⟩ := mergeSizeOneInterp_ge_two (Nat.succ_pos d)
        (singletonHierDefInterp k A) I₂' M h2 hpos2
      exact hmap_m.trans (hmap2.trans (hmap₂ M ⟨h2, hM⟩))
  · obtain ⟨hd, hw, hi⟩ := T.arbSmallHierDef_bounds
    exact ⟨by nlinarith, hw, hi⟩

end ArbHierDef

end Papers.arxiv_1704_08705
