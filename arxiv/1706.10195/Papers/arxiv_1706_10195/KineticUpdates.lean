module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thom Castermans, Bettina Speckmann, Frank
   Staals, Kevin Verbeek, "Agglomerative Clustering of Growing Squares", arXiv:1706.10195,
   https://arxiv.org/abs/1706.10195. Original paper copyright (c) 2017 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1706_10195.AugBBTree

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Dynamic 3-Layer `BB[1/4]` Range-Tree Updates and Linking-Certificate Maintenance

Formalizes Section 3.3 (`sub:Updates`, `main.tex:707-826`) of Castermans, Speckmann, Staals, and
Verbeek, *Agglomerative Clustering of Growing Squares* (`arXiv:1706.10195`).

## Main definitions

- `Papers.«arxiv-1706.10195».insertLayer3`, `deleteLayer3`: concrete 3-layer `BB[1/4]` tree
  insertions and deletions wired to `AugBBTree` and `BBQuarterTree`.
- `Papers.«arxiv-1706.10195».TreeOp`, `applySetOp`, `applySetOps`, `OptionTreeRepresents`,
  `optionPotential3D`, `applyTreeOp`, `DynamicRunSummary`, `runTreeOps`, `ValidOpSequence`.
- `Papers.«arxiv-1706.10195».fullUpdateStepCost`, `PairedRunSummary`, `runPairedOps`.

## Main results

- `lemma_updating_the_tree` (`lem:updating_the_tree`, `main.tex:729-733`): inserting or deleting
  a square in `T^L` (or `T^R`) takes `O(log^3 n)` amortized time, affects `O(log^3 n)` amortized
  kinetic tournament nodes, and contributes `O(log^3 n)` amortized entries to `∑ |P*_w|`.
- `hasLinkingCert_iff_ancestor_test` (`main.tex:783-799`): constant-time `O(1)` ancestor-testing
  characterization of linking certificates via Observation 8.
- `lemma_update` (`lem:update`, `main.tex:812-816`): full dynamic insertion or deletion in
  `(T^L, T^R)` (updating trees, linking certificates, and global event queue) takes `O(log^7 n)`
  amortized time.
-/

public section

namespace Papers.arxiv_1706_10195

open LeafTree

/-! ### Layer-3 Dynamic `BB[1/4]` Insertions and Deletions -/

/-- Concrete Layer-3 (primary `x`-tree with secondary `Layer2Tree`s) insertion. -/
noncomputable def insertLayer3 (nMax : ℕ) (p : GrowingSquare) :
    Layer3Tree → DynamicStepResult Layer3Tree
  | .leaf a assoc =>
    let _ : LinearOrder GrowingSquare := squareLinearOrder 0
    let sing := AugTree.leaf p (LeafTree.leaf p)
    if p < a then
      let res2 := insertLayer2 nMax p assoc
      let newAssoc := res2.tree.getD sing
      let t' := AugTree.node (AugTree.leaf p sing) (AugTree.leaf a assoc) newAssoc
      ⟨some t', res2.treeWork + 2, res2.affectedNodes + 2, res2.pointEntries + 2⟩
    else if a < p then
      let res2 := insertLayer2 nMax p assoc
      let newAssoc := res2.tree.getD sing
      let t' := AugTree.node (AugTree.leaf a assoc) (AugTree.leaf p sing) newAssoc
      ⟨some t', res2.treeWork + 2, res2.affectedNodes + 2, res2.pointEntries + 2⟩
    else
      ⟨some (AugTree.leaf a assoc), 1, 1, 1⟩
  | .node l r assoc =>
    let _ : LinearOrder GrowingSquare := squareLinearOrder 0
    let resA := insertLayer2 nMax p assoc
    let newAssoc := resA.tree.getD assoc
    if p ≤ l.skeleton.maxLeaf then
      let resL := insertLayer3 nMax p l
      let l' := resL.tree.getD l
      let rebal := AugTree.rebalanceAug (fun ys hy ↦ buildBalancedLayer2 ys hy) l' r newAssoc
      let rwSum := (rebal.rebuiltSubtrees.map List.length).sum
      let L := logBound nMax
      ⟨some rebal.tree,
        resL.treeWork + resA.treeWork + 3 * L * rwSum + 1,
        resL.affectedNodes + resA.affectedNodes + 6 * L * rwSum + 1,
        resL.pointEntries + resA.pointEntries + 9 * L ^ 2 * rwSum + 1⟩
    else
      let resR := insertLayer3 nMax p r
      let r' := resR.tree.getD r
      let rebal := AugTree.rebalanceAug (fun ys hy ↦ buildBalancedLayer2 ys hy) l r' newAssoc
      let rwSum := (rebal.rebuiltSubtrees.map List.length).sum
      let L := logBound nMax
      ⟨some rebal.tree,
        resR.treeWork + resA.treeWork + 3 * L * rwSum + 1,
        resR.affectedNodes + resA.affectedNodes + 6 * L * rwSum + 1,
        resR.pointEntries + resA.pointEntries + 9 * L ^ 2 * rwSum + 1⟩

private theorem insertLayer3_skeleton_eq (nMax : ℕ) (p : GrowingSquare) (t3 : Layer3Tree) :
    ∃ t3', (insertLayer3 nMax p t3).tree = some t3' ∧
      t3'.skeleton = (@LeafTree.insertBB GrowingSquare (squareLinearOrder 0) p t3.skeleton).1 := by
  let _ : LinearOrder GrowingSquare := squareLinearOrder 0
  induction t3 with
  | leaf a assoc =>
    simp only [insertLayer3, AugTree.skeleton_leaf, LeafTree.insertBB_leaf_fst]
    split_ifs <;> exact ⟨_, rfl, by simp [AugTree.skeleton_leaf, AugTree.skeleton_node]⟩
  | node l r assoc ihl ihr =>
    obtain ⟨l', hl'T, hl'S⟩ := ihl
    obtain ⟨r', hr'T, hr'S⟩ := ihr
    simp only [insertLayer3, AugTree.skeleton_node, LeafTree.insertBB_node_fst]
    split_ifs
    · rw [hl'T]; dsimp only [Option.getD_some]
      exact ⟨_, rfl, by simpa [hl'S] using (AugTree.rebalanceAug_skeleton _ l' r _).1⟩
    · rw [hr'T]; dsimp only [Option.getD_some]
      exact ⟨_, rfl, by simpa [hr'S] using (AugTree.rebalanceAug_skeleton _ l r' _).1⟩

/-- Factored potential/validity helper for the 3-metric Layer-3 rebalance step (left or right). -/
private theorem layer3_rebalance_combine {nMax : ℕ} {l l' r r' : Layer3Tree}
    {assoc a' : Layer2Tree} (wChild affChild entChild wA affA entA : ℕ)
    (hL2 : 2 ≤ logBound nMax)
    (hl'Val : l'.IsValidAssoc ValidLayer2) (hr'Val : r'.IsValidAssoc ValidLayer2)
    (ha'Val : ValidLayer2 (l'.skeleton.toList ++ r'.skeleton.toList) a')
    (hndLR' : (l'.skeleton.toList ++ r'.skeleton.toList).Nodup)
    (hgp : ∀ a ∈ l'.skeleton.toList ++ r'.skeleton.toList,
      ∀ b ∈ l'.skeleton.toList ++ r'.skeleton.toList, a ≠ b →
        a.y ≠ b.y ∧ a.gammaCoord ≠ b.gammaCoord)
    (hSkReb : 2 * (rebalanceNode l'.skeleton r'.skeleton).2 +
      (rebalanceNode l'.skeleton r'.skeleton).1.imbalancePotential ≤
      l'.skeleton.imbalancePotential + r'.skeleton.imbalancePotential +
        nodePotential l'.skeleton.leafCount r'.skeleton.leafCount + 200)
    (hNp : nodePotential l'.skeleton.leafCount r'.skeleton.leafCount ≤
      nodePotential l.skeleton.leafCount r.skeleton.leafCount + 200)
    (hAW : 2 * wA + potential2D nMax a' ≤ potential2D nMax assoc + 7230 * (logBound nMax) ^ 2)
    (hAAff : 2 * affA + potential2D nMax a' ≤ potential2D nMax assoc + 7230 * (logBound nMax) ^ 2)
    (hAEnt : 2 * entA + potential2D nMax a' ≤ potential2D nMax assoc + 7230 * (logBound nMax) ^ 2)
    (hPotW : 2 * wChild + (potential3D nMax l' + potential3D nMax r') ≤
      (potential3D nMax l + potential3D nMax r) +
        10834 * (logBound nMax) ^ 2 * (max l.skeleton.height r.skeleton.height))
    (hPotAff : 2 * affChild + (potential3D nMax l' + potential3D nMax r') ≤
      (potential3D nMax l + potential3D nMax r) +
        10834 * (logBound nMax) ^ 2 * (max l.skeleton.height r.skeleton.height))
    (hPotEnt : 2 * entChild + (potential3D nMax l' + potential3D nMax r') ≤
      (potential3D nMax l + potential3D nMax r) +
        10834 * (logBound nMax) ^ 2 * (max l.skeleton.height r.skeleton.height)) :
    let rebal := AugTree.rebalanceAug (fun zs hz ↦ buildBalancedLayer2 zs hz) l' r' a'
    let rwSum := (rebal.rebuiltSubtrees.map List.length).sum
    let L := logBound nMax
    rebal.tree.IsValidAssoc ValidLayer2 ∧
    2 * (wChild + wA + 3 * L * rwSum + 1) + potential3D nMax rebal.tree ≤
      potential3D nMax (AugTree.node l r assoc) +
        10834 * L ^ 2 * (AugTree.node l r assoc).skeleton.height ∧
    2 * (affChild + affA + 6 * L * rwSum + 1) + potential3D nMax rebal.tree ≤
      potential3D nMax (AugTree.node l r assoc) +
        10834 * L ^ 2 * (AugTree.node l r assoc).skeleton.height ∧
    2 * (entChild + entA + 9 * L ^ 2 * rwSum + 1) + potential3D nMax rebal.tree ≤
      potential3D nMax (AugTree.node l r assoc) +
        10834 * L ^ 2 * (AugTree.node l r assoc).skeleton.height := by
  set L := logBound nMax
  set Q := L ^ 2
  set rebal := AugTree.rebalanceAug (fun zs hz ↦ buildBalancedLayer2 zs hz) l' r' a'
  have hreb_sk := AugTree.rebalanceAug_skeleton (fun zs hz ↦ buildBalancedLayer2 zs hz) l' r' a'
  have hreb_sum := AugTree.rebalanceAug_rebuiltSubtrees_sum_le
    (fun zs hz ↦ buildBalancedLayer2 zs hz) l' r' a'
  have hreb_pot : rebal.tree.sumAssocPot (potential2D nMax) ≤
      l'.sumAssocPot (potential2D nMax) + r'.sumAssocPot (potential2D nMax) +
        potential2D nMax a' :=
    AugTree.rebalanceAug_sumAssocPot_le
      (fun zs hz ↦ buildBalancedLayer2 zs hz)
      (fun zs hz ↦ buildBalancedLayer2_potential2D_zero nMax zs hz) l' r' a'
  have hval : rebal.tree.IsValidAssoc ValidLayer2 :=
    AugTree.rebalanceAug_isValidAssoc _
      (fun hpr hv' ↦ ⟨hv'.1, hv'.2.1, hv'.2.2.1, hv'.2.2.2.trans hpr⟩) hl'Val hr'Val ha'Val hndLR'
      (fun zs hz hsubZ hndZ ↦ buildBalancedLayer2_valid zs hz
        (fun a ha b hb hne ↦ (hgp a (hsubZ a ha) b (hsubZ b hb) hne).1)
        (fun a ha b hb hne ↦ (hgp a (hsubZ a ha) b (hsubZ b hb) hne).2) hndZ)
  have hQ4 : 4 ≤ Q := by simpa [Q] using Nat.pow_le_pow_left hL2 2
  have h3L : 3 * L ≤ 9 * Q := by
    have : L ≤ Q := by simpa [Q] using Nat.le_self_pow (by decide : 2 ≠ 0) L
    omega
  have h6L : 6 * L ≤ 9 * Q := by
    have : L ≤ Q := by simpa [Q] using Nat.le_self_pow (by decide : 2 ≠ 0) L
    omega
  have hrw_le : (rebal.rebuiltSubtrees.map List.length).sum ≤
      (rebalanceNode l'.skeleton r'.skeleton).2 := hreb_sk.2 ▸ hreb_sum
  have hS1 : 9 * Q * (2 * (rebalanceNode l'.skeleton r'.skeleton).2 +
      (rebalanceNode l'.skeleton r'.skeleton).1.imbalancePotential) ≤
      9 * Q * (l'.skeleton.imbalancePotential + r'.skeleton.imbalancePotential +
        nodePotential l'.skeleton.leafCount r'.skeleton.leafCount + 200) :=
    Nat.mul_le_mul_left _ hSkReb
  have hS2 : 9 * Q * nodePotential l'.skeleton.leafCount r'.skeleton.leafCount ≤
      9 * Q * (nodePotential l.skeleton.leafCount r.skeleton.leafCount + 200) :=
    Nat.mul_le_mul_left _ hNp
  have hS3 : 2 * (9 * Q * (rebal.rebuiltSubtrees.map List.length).sum) ≤
      9 * Q * (2 * (rebalanceNode l'.skeleton r'.skeleton).2) := by
    have hmul := Nat.mul_le_mul_left (18 * Q) hrw_le
    linarith
  have h3' : 3 * L * (rebal.rebuiltSubtrees.map List.length).sum ≤
      9 * Q * (rebal.rebuiltSubtrees.map List.length).sum := Nat.mul_le_mul_right _ h3L
  have h6' : 6 * L * (rebal.rebuiltSubtrees.map List.length).sum ≤
      9 * Q * (rebal.rebuiltSubtrees.map List.length).sum := Nat.mul_le_mul_right _ h6L
  have hlin_comb : ∀ {cC cA cR : ℕ},
      cR ≤ 9 * Q * (rebal.rebuiltSubtrees.map List.length).sum →
      2 * cA + potential2D nMax a' ≤ potential2D nMax assoc + 7230 * Q →
      2 * cC + (9 * Q * l'.skeleton.imbalancePotential + l'.sumAssocPot (potential2D nMax) +
        (9 * Q * r'.skeleton.imbalancePotential + r'.sumAssocPot (potential2D nMax))) ≤
        (9 * Q * l.skeleton.imbalancePotential + l.sumAssocPot (potential2D nMax) +
          (9 * Q * r.skeleton.imbalancePotential + r.sumAssocPot (potential2D nMax))) +
          10834 * Q * max l.skeleton.height r.skeleton.height →
      2 * (cC + cA + cR + 1) +
        (9 * Q * (rebalanceNode l'.skeleton r'.skeleton).1.imbalancePotential +
          rebal.tree.sumAssocPot (potential2D nMax)) ≤
        9 * Q * (l.skeleton.imbalancePotential + r.skeleton.imbalancePotential +
          nodePotential l.skeleton.leafCount r.skeleton.leafCount) +
        (l.sumAssocPot (potential2D nMax) + r.sumAssocPot (potential2D nMax) +
          potential2D nMax assoc) +
        10834 * Q * (1 + max l.skeleton.height r.skeleton.height) := by
    intro cC cA cR hcR hcA hcC
    have hd1 : 9 * Q * (2 * (rebalanceNode l'.skeleton r'.skeleton).2 +
        (rebalanceNode l'.skeleton r'.skeleton).1.imbalancePotential) =
        9 * Q * (2 * (rebalanceNode l'.skeleton r'.skeleton).2) +
        9 * Q * (rebalanceNode l'.skeleton r'.skeleton).1.imbalancePotential := by ring
    have hd2 : 9 * Q * (l'.skeleton.imbalancePotential + r'.skeleton.imbalancePotential +
        nodePotential l'.skeleton.leafCount r'.skeleton.leafCount + 200) =
        9 * Q * l'.skeleton.imbalancePotential + 9 * Q * r'.skeleton.imbalancePotential +
        9 * Q * nodePotential l'.skeleton.leafCount r'.skeleton.leafCount + 1800 * Q := by ring
    have hd3 : 9 * Q * (nodePotential l.skeleton.leafCount r.skeleton.leafCount + 200) =
        9 * Q * nodePotential l.skeleton.leafCount r.skeleton.leafCount + 1800 * Q := by ring
    have hd4 : 9 * Q * (l.skeleton.imbalancePotential + r.skeleton.imbalancePotential +
        nodePotential l.skeleton.leafCount r.skeleton.leafCount) =
        9 * Q * l.skeleton.imbalancePotential + 9 * Q * r.skeleton.imbalancePotential +
        9 * Q * nodePotential l.skeleton.leafCount r.skeleton.leafCount := by ring
    have hd5 : 10834 * Q * (1 + max l.skeleton.height r.skeleton.height) =
        10834 * Q * max l.skeleton.height r.skeleton.height + 10834 * Q := by ring
    omega
  refine ⟨hval, ?_, ?_, ?_⟩
  · simp only [potential3D_eq, AugTree.skeleton_node, AugTree.sumAssocPot_node,
      imbalancePotential_node, height_node] at hPotW ⊢
    rw [hreb_sk.1]
    exact hlin_comb h3' hAW hPotW
  · simp only [potential3D_eq, AugTree.skeleton_node, AugTree.sumAssocPot_node,
      imbalancePotential_node, height_node] at hPotAff ⊢
    rw [hreb_sk.1]
    exact hlin_comb h6' hAAff hPotAff
  · simp only [potential3D_eq, AugTree.skeleton_node, AugTree.sumAssocPot_node,
      imbalancePotential_node, height_node] at hPotEnt ⊢
    rw [hreb_sk.1]
    exact hlin_comb le_rfl hAEnt hPotEnt

private theorem insertLayer3_spec (nMax : ℕ) (p : GrowingSquare) {t3 : Layer3Tree}
    (hv : t3.IsValid)
    (hgp : ∀ a ∈ p :: t3.skeleton.toList, ∀ b ∈ p :: t3.skeleton.toList, a ≠ b →
      a.x ≠ b.x ∧ a.y ≠ b.y ∧ a.gammaCoord ≠ b.gammaCoord)
    (hn : t3.skeleton.leafCount ≤ nMax) :
    let res := insertLayer3 nMax p t3
    ∃ t3', res.tree = some t3' ∧ t3'.IsValid ∧
      (∀ y, y ∈ t3'.skeleton.toList ↔ y = p ∨ y ∈ t3.skeleton.toList) ∧
      2 * res.treeWork + potential3D nMax t3' ≤
        potential3D nMax t3 + 32502 * (logBound nMax) ^ 3 ∧
      2 * res.affectedNodes + potential3D nMax t3' ≤
        potential3D nMax t3 + 32502 * (logBound nMax) ^ 3 ∧
      2 * res.pointEntries + potential3D nMax t3' ≤
        potential3D nMax t3 + 32502 * (logBound nMax) ^ 3 := by
  let _ : LinearOrder GrowingSquare := squareLinearOrder 0
  set L := logBound nMax
  have hL2 : 2 ≤ L := two_le_logBound nMax
  have hL2_sq : 4 ≤ L ^ 2 := Nat.pow_le_pow_left hL2 2
  have hrec : ∀ (t : Layer3Tree), t.IsValid →
      (∀ a ∈ p :: t.skeleton.toList, ∀ b ∈ p :: t.skeleton.toList, a ≠ b →
        a.x ≠ b.x ∧ a.y ≠ b.y ∧ a.gammaCoord ≠ b.gammaCoord) →
      t.skeleton.leafCount ≤ nMax →
      ∃ t', (insertLayer3 nMax p t).tree = some t' ∧
        t'.IsValidAssoc ValidLayer2 ∧
        2 * (insertLayer3 nMax p t).treeWork + potential3D nMax t' ≤
          potential3D nMax t + 10834 * L ^ 2 * t.skeleton.height ∧
        2 * (insertLayer3 nMax p t).affectedNodes + potential3D nMax t' ≤
          potential3D nMax t + 10834 * L ^ 2 * t.skeleton.height ∧
        2 * (insertLayer3 nMax p t).pointEntries + potential3D nMax t' ≤
          potential3D nMax t + 10834 * L ^ 2 * t.skeleton.height := by
    intro t
    induction t with
    | leaf a assoc =>
      intro hvT hgpT hnT
      have hvalA : ValidLayer2 [a] assoc := (AugTree.isValidAssoc_leaf_iff _ _ _).mp hvT.2.2
      have hcntA : assoc.skeleton.leafCount ≤ nMax := by
        rw [← assoc.skeleton.toList_length, hvalA.2.2.2.length_eq]
        simpa only [AugTree.skeleton_leaf, leafCount_leaf, List.length_singleton] using hnT
      have hpotA0 : potential2D nMax assoc = 0 := potential2D_eq_zero_of_valid_singleton hvalA
      have h2 := insertLayer2_spec nMax p hvalA
        (fun u hu v hv' hne ↦ (hgpT u (by simpa using hu) v (by simpa using hv') hne).2.1)
        (fun u hu v hv' hne ↦ (hgpT u (by simpa using hu) v (by simpa using hv') hne).2.2) hcntA
      rcases h2 with ⟨a', ha'T, ha'BST, ha'BB, ha'Val, ha'Mem, ha'W, ha'Aff, ha'Ent⟩
      have hsing_val : ValidLayer2 [p] (AugTree.leaf p (LeafTree.leaf p)) :=
        ⟨by simp [LeafTree.map_leaf], by simp [AugTree.skeleton_leaf],
          (AugTree.isValidAssoc_leaf_iff _ _ _).mpr
            ⟨by simp [LeafTree.map_leaf], isBBQuarter_leaf p, by simp⟩, by simp⟩
      have hsing_pot : potential2D nMax (AugTree.leaf p (LeafTree.leaf p)) = 0 := by
        simp [potential2D_eq]
      have hnp : nodePotential 1 1 = 0 := nodePotential_eq_zero_of_lt (by omega)
      have hndA' : a'.skeleton.toList.Nodup :=
        @isBST_nodup_gen GrowingSquare (squareLinearOrder 1) _
          (isBST_squareLinearOrder_of_map 1 ha'BST)
      unfold insertLayer3; dsimp only
      split_ifs with hlt1 hlt2
      · refine ⟨_, rfl, ?_, ?_, ?_, ?_⟩
        · have hperm2 : a'.skeleton.toList.Perm ([p] ++ [a]) :=
            (List.perm_ext_iff_of_nodup hndA' (by simp [ne_of_lt hlt1])).mpr
              (fun y ↦ by rw [ha'Mem]; simp)
          rw [AugTree.isValidAssoc_node_iff]
          refine ⟨(AugTree.isValidAssoc_leaf_iff _ _ _).mpr hsing_val, hvT.2.2, ?_⟩
          rw [ha'T]; simp only [Option.getD_some, AugTree.skeleton_leaf, toList_leaf]
          exact ⟨ha'BST, ha'BB, ha'Val, hperm2⟩
        all_goals
          rw [ha'T]
          simp only [Option.getD_some, potential3D_eq, AugTree.skeleton_node, AugTree.skeleton_leaf,
            imbalancePotential_node, imbalancePotential_leaf, leafCount_leaf,
            AugTree.sumAssocPot_node, AugTree.sumAssocPot_leaf, height_leaf, mul_one, hsing_pot,
            hnp, hpotA0]
          dsimp only [L] at hL2_sq ⊢
          omega
      · refine ⟨_, rfl, ?_, ?_, ?_, ?_⟩
        · have hperm2 : a'.skeleton.toList.Perm ([a] ++ [p]) :=
            (List.perm_ext_iff_of_nodup hndA' (by simp [ne_of_lt hlt2])).mpr
              (fun y ↦ by rw [ha'Mem]; simp [or_comm])
          rw [AugTree.isValidAssoc_node_iff]
          refine ⟨hvT.2.2, (AugTree.isValidAssoc_leaf_iff _ _ _).mpr hsing_val, ?_⟩
          rw [ha'T]; simp only [Option.getD_some, AugTree.skeleton_leaf, toList_leaf]
          exact ⟨ha'BST, ha'BB, ha'Val, hperm2⟩
        all_goals
          rw [ha'T]
          simp only [Option.getD_some, potential3D_eq, AugTree.skeleton_node, AugTree.skeleton_leaf,
            imbalancePotential_node, imbalancePotential_leaf, leafCount_leaf,
            AugTree.sumAssocPot_node, AugTree.sumAssocPot_leaf, height_leaf, mul_one, hsing_pot,
            hnp, hpotA0]
          dsimp only [L] at hL2_sq ⊢
          omega
      · refine ⟨_, rfl, hvT.2.2, ?_, ?_, ?_⟩ <;>
          (simp only [potential3D_eq, AugTree.skeleton_leaf, height_leaf, mul_one];
            dsimp only [L] at hL2_sq ⊢; omega)
    | node l r assoc ihl ihr =>
      intro hvT hgpT hnT
      rcases hvT with ⟨hbstT, hbbT, hvalNode⟩
      rcases (AugTree.isValidAssoc_node_iff _ _ _ _).mp hvalNode with ⟨hvalL, hvalR, hvalA⟩
      rw [AugTree.skeleton_node, LeafTree.map_node, isBST_node_iff] at hbstT
      rw [AugTree.skeleton_node, isBBQuarter_node_iff] at hbbT
      rw [AugTree.skeleton_node, leafCount_node] at hnT
      have hsubL : ∀ a ∈ p :: l.skeleton.toList,
          a ∈ p :: (AugTree.node l r assoc).skeleton.toList := fun a ha ↦ by
        rcases List.mem_cons.mp ha with rfl | h
        · exact List.mem_cons_self
        · simp [h]
      have hsubR : ∀ a ∈ p :: r.skeleton.toList,
          a ∈ p :: (AugTree.node l r assoc).skeleton.toList := fun a ha ↦ by
        rcases List.mem_cons.mp ha with rfl | h
        · exact List.mem_cons_self
        · simp [h]
      have hcntA : assoc.skeleton.leafCount ≤ nMax := by
        rw [← assoc.skeleton.toList_length, hvalA.2.2.2.length_eq, List.length_append,
          toList_length, toList_length]; omega
      have h2 := insertLayer2_spec nMax p hvalA
        (fun a ha b hb hne ↦ (hgpT a (by simpa using ha) b (by simpa using hb) hne).2.1)
        (fun a ha b hb hne ↦ (hgpT a (by simpa using ha) b (by simpa using hb) hne).2.2) hcntA
      rcases h2 with ⟨a', ha'T, ha'BST, ha'BB, ha'Val, ha'Mem, ha'W, ha'Aff, ha'Ent⟩
      have hbst_sk : (LeafTree.node l.skeleton r.skeleton).IsBST :=
        isBST_squareLinearOrder_of_map 0 (by rw [LeafTree.map_node, isBST_node_iff]; exact hbstT)
      have hndA' : a'.skeleton.toList.Nodup :=
        @isBST_nodup_gen GrowingSquare (squareLinearOrder 1) _
          (isBST_squareLinearOrder_of_map 1 ha'BST)
      unfold insertLayer3; dsimp only
      split_ifs with hle
      · have hL_ih := ihl ⟨hbstT.1, hbbT.1, hvalL⟩
          (fun a ha b hb ↦ hgpT a (hsubL a ha) b (hsubL b hb)) (by omega)
        rcases hL_ih with ⟨l', hl'T, hl'Val, hl'W, hl'Aff, hl'Ent⟩
        obtain ⟨l'_, hl'_T, hl'_S⟩ := insertLayer3_skeleton_eq nMax p l
        rw [hl'T, Option.some.injEq] at hl'_T; subst hl'_T
        dsimp only; rw [hl'T, ha'T]; dsimp only [Option.getD_some]
        have hl'_cnt := LeafTree.insertBB_leafCount_le p l.skeleton
        have hl'_bb := LeafTree.insertBB_isBBQuarter p hbbT.1
        have hreb_sk_pot := LeafTree.rebalanceNode_potential (l := l'.skeleton) (r := r.skeleton)
          (hl'_S ▸ hl'_bb) hbbT.2.1 (by rw [hl'_S]; omega) (by rw [hl'_S]; omega)
        rw [imbalancePotential_node] at hreb_sk_pot
        have hndLR' : (l'.skeleton.toList ++ r.skeleton.toList).Nodup := by
          have hnd_all := isBST_nodup_gen (LeafTree.insertBB_isBST p hbst_sk).1
          simp only [LeafTree.insertBB_node_fst, hle, ↓reduceIte] at hnd_all
          rw [rebalanceNode_toList, ← hl'_S] at hnd_all; exact hnd_all
        have hmemLR' : ∀ y, y ∈ l'.skeleton.toList ++ r.skeleton.toList ↔
            y = p ∨ y ∈ l.skeleton.toList ++ r.skeleton.toList := fun y ↦ by
          have hbstL := (isBST_node_iff l.skeleton r.skeleton).mp hbst_sk
          have hm := @LeafTree.insertBB_mem_iff GrowingSquare (squareLinearOrder 0) p
            l.skeleton hbstL.1 y
          rw [List.mem_append, List.mem_append, hl'_S, hm, or_assoc]
        have hmL := Nat.mul_le_mul_left (10834 * L ^ 2)
          (le_max_left l.skeleton.height r.skeleton.height)
        have hcomb := layer3_rebalance_combine (nMax := nMax) (l := l) (l' := l') (r := r) (r' := r)
          (assoc := assoc) (a' := a')
          (insertLayer3 nMax p l).treeWork (insertLayer3 nMax p l).affectedNodes
          (insertLayer3 nMax p l).pointEntries (insertLayer2 nMax p assoc).treeWork
          (insertLayer2 nMax p assoc).affectedNodes (insertLayer2 nMax p assoc).pointEntries
          hL2 hl'Val hvalR
          ⟨ha'BST, ha'BB, ha'Val, (List.perm_ext_iff_of_nodup hndA' hndLR').mpr
            (fun y ↦ by rw [ha'Mem, hmemLR'])⟩ hndLR'
          (fun a ha b hb hne ↦ (hgpT a (by have := (hmemLR' a).mp ha; simpa using this)
            b (by have := (hmemLR' b).mp hb; simpa using this) hne).2)
          hreb_sk_pot (nodePotential_add_one_left_le hbbT.2.2.1 hbbT.2.2.2 (hl'_S ▸ hl'_cnt))
          ha'W ha'Aff ha'Ent
          (by change _ ≤ _ + 10834 * L ^ 2 * _; omega)
          (by change _ ≤ _ + 10834 * L ^ 2 * _; omega)
          (by change _ ≤ _ + 10834 * L ^ 2 * _; omega)
        exact ⟨_, rfl, hcomb.1, hcomb.2.1, hcomb.2.2.1, hcomb.2.2.2⟩
      · have hR_ih := ihr ⟨hbstT.2.1, hbbT.2.1, hvalR⟩
          (fun a ha b hb ↦ hgpT a (hsubR a ha) b (hsubR b hb)) (by omega)
        rcases hR_ih with ⟨r', hr'T, hr'Val, hr'W, hr'Aff, hr'Ent⟩
        obtain ⟨r'_, hr'_T, hr'_S⟩ := insertLayer3_skeleton_eq nMax p r
        rw [hr'T, Option.some.injEq] at hr'_T; subst hr'_T
        dsimp only; rw [hr'T, ha'T]; dsimp only [Option.getD_some]
        have hr'_cnt := LeafTree.insertBB_leafCount_le p r.skeleton
        have hr'_bb := LeafTree.insertBB_isBBQuarter p hbbT.2.1
        have hreb_sk_pot := LeafTree.rebalanceNode_potential (l := l.skeleton) (r := r'.skeleton)
          hbbT.1 (hr'_S ▸ hr'_bb) (by rw [hr'_S]; omega) (by rw [hr'_S]; omega)
        rw [imbalancePotential_node] at hreb_sk_pot
        have hndLR' : (l.skeleton.toList ++ r'.skeleton.toList).Nodup := by
          have hnd_all := isBST_nodup_gen (LeafTree.insertBB_isBST p hbst_sk).1
          simp only [LeafTree.insertBB_node_fst, hle, ↓reduceIte] at hnd_all
          rw [rebalanceNode_toList, ← hr'_S] at hnd_all; exact hnd_all
        have hmemLR' : ∀ y, y ∈ l.skeleton.toList ++ r'.skeleton.toList ↔
            y = p ∨ y ∈ l.skeleton.toList ++ r.skeleton.toList := fun y ↦ by
          have hbstR := (isBST_node_iff l.skeleton r.skeleton).mp hbst_sk
          have hm := @LeafTree.insertBB_mem_iff GrowingSquare (squareLinearOrder 0) p
            r.skeleton hbstR.2.1 y
          rw [List.mem_append, List.mem_append, hr'_S, hm, or_left_comm]
        have hmR := Nat.mul_le_mul_left (10834 * L ^ 2)
          (le_max_right l.skeleton.height r.skeleton.height)
        have hcomb := layer3_rebalance_combine (nMax := nMax) (l := l) (l' := l) (r := r) (r' := r')
          (assoc := assoc) (a' := a')
          (insertLayer3 nMax p r).treeWork (insertLayer3 nMax p r).affectedNodes
          (insertLayer3 nMax p r).pointEntries (insertLayer2 nMax p assoc).treeWork
          (insertLayer2 nMax p assoc).affectedNodes (insertLayer2 nMax p assoc).pointEntries
          hL2 hvalL hr'Val
          ⟨ha'BST, ha'BB, ha'Val, (List.perm_ext_iff_of_nodup hndA' hndLR').mpr
            (fun y ↦ by rw [ha'Mem, hmemLR'])⟩ hndLR'
          (fun a ha b hb hne ↦ (hgpT a (by have := (hmemLR' a).mp ha; simpa using this)
            b (by have := (hmemLR' b).mp hb; simpa using this) hne).2)
          hreb_sk_pot (nodePotential_add_one_right_le hbbT.2.2.1 hbbT.2.2.2 (hr'_S ▸ hr'_cnt))
          ha'W ha'Aff ha'Ent
          (by change _ ≤ _ + 10834 * L ^ 2 * _; omega)
          (by change _ ≤ _ + 10834 * L ^ 2 * _; omega)
          (by change _ ≤ _ + 10834 * L ^ 2 * _; omega)
        exact ⟨_, rfl, hcomb.1, hcomb.2.1, hcomb.2.2.1, hcomb.2.2.2⟩
  obtain ⟨t3', ht3'T, ht3'Val, ht3'W, ht3'Aff, ht3'Ent⟩ := hrec t3 hv hgp hn
  obtain ⟨t3'_, ht3'_T, ht3'_S⟩ := insertLayer3_skeleton_eq nMax p t3
  rw [ht3'T, Option.some.injEq] at ht3'_T; subst ht3'_T
  have hbst_sk : t3.skeleton.IsBST := isBST_squareLinearOrder_of_map 0 hv.1
  have hbst' := (LeafTree.insertBB_isBST p hbst_sk).1
  have hbb' := LeafTree.insertBB_isBBQuarter p hv.2.1
  have hmem' := LeafTree.insertBB_mem_iff p hbst_sk
  have hH : t3.skeleton.height ≤ 3 * L :=
    le_trans (KineticRangeTree3D.height_le_three_mul_logBound hv.2.1)
      (Nat.mul_le_mul_left 3 (logBound_mono hn))
  have hmul : 10834 * L ^ 2 * t3.skeleton.height ≤ 32502 * L ^ 3 := by
    calc
      10834 * L ^ 2 * t3.skeleton.height ≤ 10834 * L ^ 2 * (3 * L) :=
        Nat.mul_le_mul_left _ hH
      _ = 32502 * L ^ 3 := by ring
  refine ⟨t3', ht3'T, ⟨?_, ht3'_S ▸ hbb', ht3'Val⟩,
    fun y ↦ by rw [ht3'_S, hmem' y],
    le_trans ht3'W (Nat.add_le_add_left hmul _),
    le_trans ht3'Aff (Nat.add_le_add_left hmul _),
    le_trans ht3'Ent (Nat.add_le_add_left hmul _)⟩
  apply isBST_map_of_squareLinearOrder 0 (ht3'_S ▸ hbst')
  intro a ha b hb hne
  have ha' : a ∈ p :: t3.skeleton.toList := by
    rw [ht3'_S, hmem' a] at ha
    rcases ha with rfl | h
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ h
  have hb' : b ∈ p :: t3.skeleton.toList := by
    rw [ht3'_S, hmem' b] at hb
    rcases hb with rfl | h
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ h
  exact (hgp a ha' b hb' hne).1

/-- Concrete Layer-3 (primary `x`-tree with secondary `Layer2Tree`s) deletion. -/
noncomputable def deleteLayer3 (nMax : ℕ) (p : GrowingSquare) :
    Layer3Tree → DynamicStepResult Layer3Tree
  | .leaf a assoc =>
    let _ : LinearOrder GrowingSquare := squareLinearOrder 0
    if p = a then ⟨none, 1, 1, 1⟩ else ⟨some (AugTree.leaf a assoc), 1, 1, 1⟩
  | .node l r assoc =>
    let _ : LinearOrder GrowingSquare := squareLinearOrder 0
    if p ≤ l.skeleton.maxLeaf then
      let resL := deleteLayer3 nMax p l
      match resL.tree with
      | none =>
        ⟨some r, resL.treeWork + 1, resL.affectedNodes + 1, resL.pointEntries + 1⟩
      | some l' =>
        let resA := deleteLayer2 nMax p assoc
        let newAssoc := resA.tree.getD assoc
        let rebal := AugTree.rebalanceAug (fun ys hy ↦ buildBalancedLayer2 ys hy) l' r newAssoc
        let rwSum := (rebal.rebuiltSubtrees.map List.length).sum
        let L := logBound nMax
        ⟨some rebal.tree,
          resL.treeWork + resA.treeWork + 3 * L * rwSum + 1,
          resL.affectedNodes + resA.affectedNodes + 6 * L * rwSum + 1,
          resL.pointEntries + resA.pointEntries + 9 * L ^ 2 * rwSum + 1⟩
    else
      let resR := deleteLayer3 nMax p r
      match resR.tree with
      | none =>
        ⟨some l, resR.treeWork + 1, resR.affectedNodes + 1, resR.pointEntries + 1⟩
      | some r' =>
        let resA := deleteLayer2 nMax p assoc
        let newAssoc := resA.tree.getD assoc
        let rebal := AugTree.rebalanceAug (fun ys hy ↦ buildBalancedLayer2 ys hy) l r' newAssoc
        let rwSum := (rebal.rebuiltSubtrees.map List.length).sum
        let L := logBound nMax
        ⟨some rebal.tree,
          resR.treeWork + resA.treeWork + 3 * L * rwSum + 1,
          resR.affectedNodes + resA.affectedNodes + 6 * L * rwSum + 1,
          resR.pointEntries + resA.pointEntries + 9 * L ^ 2 * rwSum + 1⟩

private theorem deleteLayer3_skeleton_eq (nMax : ℕ) (p : GrowingSquare) (t3 : Layer3Tree) :
    (deleteLayer3 nMax p t3).tree.map AugTree.skeleton =
      (@LeafTree.deleteBB GrowingSquare (squareLinearOrder 0) p t3.skeleton).tree := by
  let _ : LinearOrder GrowingSquare := squareLinearOrder 0
  induction t3 with
  | leaf a assoc =>
    simp only [deleteLayer3, AugTree.skeleton_leaf, LeafTree.deleteBB_leaf_tree]
    split_ifs <;> simp [AugTree.skeleton_leaf]
  | node l r assoc ihl ihr =>
    simp only [deleteLayer3, AugTree.skeleton_node, LeafTree.deleteBB_node_tree]
    split_ifs
    · cases hL : (deleteLayer3 nMax p l).tree with
      | none => rw [hL] at ihl; simp only [Option.map_none] at ihl; rw [← ihl]; rfl
      | some l' =>
        rw [hL] at ihl; simp only [Option.map_some] at ihl; rw [← ihl]
        simpa using congrArg Option.some (AugTree.rebalanceAug_skeleton _ l' r _).1
    · cases hR : (deleteLayer3 nMax p r).tree with
      | none => rw [hR] at ihr; simp only [Option.map_none] at ihr; rw [← ihr]; rfl
      | some r' =>
        rw [hR] at ihr; simp only [Option.map_some] at ihr; rw [← ihr]
        simpa using congrArg Option.some (AugTree.rebalanceAug_skeleton _ l r' _).1

private theorem deleteLayer3_spec (nMax : ℕ) (p : GrowingSquare) {t3 : Layer3Tree}
    (hv : t3.IsValid)
    (hgp : ∀ a ∈ t3.skeleton.toList, ∀ b ∈ t3.skeleton.toList, a ≠ b →
      a.x ≠ b.x ∧ a.y ≠ b.y ∧ a.gammaCoord ≠ b.gammaCoord)
    (hn : t3.skeleton.leafCount ≤ nMax) :
    let res := deleteLayer3 nMax p t3
    (match res.tree with
    | none => t3.skeleton.toList = [p]
    | some t3' =>
      t3'.IsValid ∧ ∀ y, y ∈ t3'.skeleton.toList ↔ y ≠ p ∧ y ∈ t3.skeleton.toList) ∧
    2 * res.treeWork + (match res.tree with | none => 0 | some t3' => potential3D nMax t3') ≤
      potential3D nMax t3 + 32502 * (logBound nMax) ^ 3 ∧
    2 * res.affectedNodes + (match res.tree with | none => 0 | some t3' => potential3D nMax t3') ≤
      potential3D nMax t3 + 32502 * (logBound nMax) ^ 3 ∧
    2 * res.pointEntries + (match res.tree with | none => 0 | some t3' => potential3D nMax t3') ≤
      potential3D nMax t3 + 32502 * (logBound nMax) ^ 3 := by
  let _ : LinearOrder GrowingSquare := squareLinearOrder 0
  set L := logBound nMax
  have hL2 : 2 ≤ L := two_le_logBound nMax
  have hL2_sq : 4 ≤ L ^ 2 := Nat.pow_le_pow_left hL2 2
  have hrec : ∀ (t : Layer3Tree), t.IsValid →
      (∀ a ∈ t.skeleton.toList, ∀ b ∈ t.skeleton.toList, a ≠ b →
        a.x ≠ b.x ∧ a.y ≠ b.y ∧ a.gammaCoord ≠ b.gammaCoord) →
      t.skeleton.leafCount ≤ nMax →
      (match (deleteLayer3 nMax p t).tree with
      | none => True
      | some t' => t'.IsValidAssoc ValidLayer2) ∧
      2 * (deleteLayer3 nMax p t).treeWork +
        (match (deleteLayer3 nMax p t).tree with | none => 0 | some t' => potential3D nMax t') ≤
        potential3D nMax t + 10834 * L ^ 2 * t.skeleton.height ∧
      2 * (deleteLayer3 nMax p t).affectedNodes +
        (match (deleteLayer3 nMax p t).tree with | none => 0 | some t' => potential3D nMax t') ≤
        potential3D nMax t + 10834 * L ^ 2 * t.skeleton.height ∧
      2 * (deleteLayer3 nMax p t).pointEntries +
        (match (deleteLayer3 nMax p t).tree with | none => 0 | some t' => potential3D nMax t') ≤
        potential3D nMax t + 10834 * L ^ 2 * t.skeleton.height := by
    intro t
    induction t with
    | leaf a assoc =>
      intro hvT _ _
      unfold deleteLayer3; dsimp only; split_ifs
      · refine ⟨trivial, ?_, ?_, ?_⟩ <;>
          (simp only [AugTree.skeleton_leaf, height_leaf, mul_one]; nlinarith)
      · refine ⟨hvT.2.2, ?_, ?_, ?_⟩ <;>
          (simp only [AugTree.skeleton_leaf, height_leaf, mul_one]; nlinarith)
    | node l r assoc ihl ihr =>
      intro hvT hgpT hnT
      rcases hvT with ⟨hbstT, hbbT, hvalNode⟩
      rcases (AugTree.isValidAssoc_node_iff _ _ _ _).mp hvalNode with ⟨hvalL, hvalR, hvalA⟩
      rw [AugTree.skeleton_node, LeafTree.map_node, isBST_node_iff] at hbstT
      rw [AugTree.skeleton_node, isBBQuarter_node_iff] at hbbT
      rw [AugTree.skeleton_node, leafCount_node] at hnT
      have hcntA : assoc.skeleton.leafCount ≤ nMax := by
        rw [← assoc.skeleton.toList_length, hvalA.2.2.2.length_eq, List.length_append,
          toList_length, toList_length]; omega
      have hA_ge2 : 2 ≤ assoc.skeleton.leafCount := by
        rw [← assoc.skeleton.toList_length, hvalA.2.2.2.length_eq, List.length_append,
          toList_length, toList_length]
        have := l.skeleton.one_le_leafCount; have := r.skeleton.one_le_leafCount; omega
      have hA_some : ∃ a', (deleteLayer2 nMax p assoc).tree = some a' := by
        have hskA := deleteLayer2_skeleton_eq nMax p assoc
        have hlc :=
          @LeafTree.deleteBB_leafCount GrowingSquare (squareLinearOrder 1) p assoc.skeleton
        cases htr : (deleteLayer2 nMax p assoc).tree with
        | none => rw [htr] at hskA; simp only [Option.map_none] at hskA; rw [← hskA] at hlc; omega
        | some a' => exact ⟨a', rfl⟩
      rcases hA_some with ⟨a', ha'T⟩
      have hA := deleteLayer2_spec nMax p hvalA
        (fun a ha b hb hne ↦ (hgpT a (by simpa using ha) b (by simpa using hb) hne).2.1)
        (fun a ha b hb hne ↦ (hgpT a (by simpa using ha) b (by simpa using hb) hne).2.2) hcntA
      dsimp only at hA; rw [ha'T] at hA
      rcases hA with ⟨⟨ha'BST, ha'BB, ha'Val, ha'Mem⟩, ha'W, ha'Aff, ha'Ent⟩
      have hbst_sk : (LeafTree.node l.skeleton r.skeleton).IsBST :=
        isBST_squareLinearOrder_of_map 0 (by rw [LeafTree.map_node, isBST_node_iff]; exact hbstT)
      have hndA' : a'.skeleton.toList.Nodup :=
        @isBST_nodup_gen GrowingSquare (squareLinearOrder 1) _
          (isBST_squareLinearOrder_of_map 1 ha'BST)
      unfold deleteLayer3; dsimp only
      split_ifs with hle
      · have hL_ih := ihl ⟨hbstT.1, hbbT.1, hvalL⟩
          (fun a ha b hb ↦ hgpT a (by simp [ha]) b (by simp [hb])) (by omega)
        rcases hL_ih with ⟨hl'Val, hl'W, hl'Aff, hl'Ent⟩
        have hskL := deleteLayer3_skeleton_eq nMax p l
        cases htrL : (deleteLayer3 nMax p l).tree with
        | none =>
          rw [htrL] at hl'W hl'Aff hl'Ent
          dsimp only at hl'W hl'Aff hl'Ent
          refine ⟨hvalR, ?_, ?_, ?_⟩
          all_goals
            simp only [potential3D_eq, AugTree.skeleton_node, AugTree.sumAssocPot_node,
              imbalancePotential_node, height_node] at hl'W hl'Aff hl'Ent ⊢
            dsimp only [L] at hL2_sq hl'W hl'Aff hl'Ent ⊢
            have hmul : 10834 * logBound nMax ^ 2 * (1 + l.skeleton.height) ≤
                10834 * logBound nMax ^ 2 * (1 + max l.skeleton.height r.skeleton.height) :=
              Nat.mul_le_mul_left _ (Nat.add_le_add_left (le_max_left _ _) 1)
            have hd1 : 9 * logBound nMax ^ 2 *
                (l.skeleton.imbalancePotential + r.skeleton.imbalancePotential +
                  nodePotential l.skeleton.leafCount r.skeleton.leafCount) =
                9 * logBound nMax ^ 2 * l.skeleton.imbalancePotential +
                9 * logBound nMax ^ 2 * r.skeleton.imbalancePotential +
                9 * logBound nMax ^ 2 *
                  nodePotential l.skeleton.leafCount r.skeleton.leafCount := by ring
            have hd2 : 10834 * logBound nMax ^ 2 * (1 + l.skeleton.height) =
                10834 * logBound nMax ^ 2 * l.skeleton.height + 10834 * logBound nMax ^ 2 := by ring
            omega
        | some l' =>
          rw [htrL] at hl'Val hl'W hl'Aff hl'Ent hskL
          dsimp only at hl'W hl'Aff hl'Ent
          have hskL' : (LeafTree.deleteBB p l.skeleton).tree = some l'.skeleton := hskL.symm
          rw [ha'T]; dsimp only [Option.getD_some]
          have hl'_cnt := LeafTree.deleteBB_leafCount p l.skeleton; rw [hskL'] at hl'_cnt
          have hl'_bb := LeafTree.deleteBB_isBBQuarter p hbbT.1; rw [hskL'] at hl'_bb
          have hreb_sk_pot := LeafTree.rebalanceNode_potential (l := l'.skeleton) (r := r.skeleton)
            hl'_bb hbbT.2.1 (by omega) (by omega)
          rw [imbalancePotential_node] at hreb_sk_pot
          have hspec_all := LeafTree.deleteBB_spec p hbst_sk
          have htr_all : (LeafTree.deleteBB p (LeafTree.node l.skeleton r.skeleton)).tree =
              some (rebalanceNode l'.skeleton r.skeleton).1 := by
            rw [LeafTree.deleteBB_node_tree]; simp only [hle, ↓reduceIte, hskL']
          rw [htr_all] at hspec_all
          have hndLR' : (l'.skeleton.toList ++ r.skeleton.toList).Nodup := by
            rw [← rebalanceNode_toList]; exact isBST_nodup_gen hspec_all.1
          have hmemLR' : ∀ y, y ∈ l'.skeleton.toList ++ r.skeleton.toList ↔
              y ≠ p ∧ y ∈ l.skeleton.toList ++ r.skeleton.toList := fun y ↦ by
            rw [← rebalanceNode_toList, hspec_all.2.2.2 y, toList_node]
          have hmL := Nat.mul_le_mul_left (10834 * L ^ 2)
            (le_max_left l.skeleton.height r.skeleton.height)
          exact layer3_rebalance_combine (nMax := nMax) (l := l) (l' := l') (r := r) (r' := r)
            (assoc := assoc) (a' := a')
            (deleteLayer3 nMax p l).treeWork (deleteLayer3 nMax p l).affectedNodes
            (deleteLayer3 nMax p l).pointEntries (deleteLayer2 nMax p assoc).treeWork
            (deleteLayer2 nMax p assoc).affectedNodes (deleteLayer2 nMax p assoc).pointEntries
            hL2 hl'Val hvalR
            ⟨ha'BST, ha'BB, ha'Val, (List.perm_ext_iff_of_nodup hndA' hndLR').mpr
              (fun y ↦ by rw [ha'Mem, hmemLR'])⟩ hndLR'
            (fun a ha b hb hne ↦ (hgpT a (by simpa using ((hmemLR' a).mp ha).2)
              b (by simpa using ((hmemLR' b).mp hb).2) hne).2)
            hreb_sk_pot (nodePotential_sub_one_left_le hl'_cnt) ha'W ha'Aff ha'Ent
            (by change _ ≤ _ + 10834 * L ^ 2 * _; omega)
            (by change _ ≤ _ + 10834 * L ^ 2 * _; omega)
            (by change _ ≤ _ + 10834 * L ^ 2 * _; omega)
      · have hR_ih := ihr ⟨hbstT.2.1, hbbT.2.1, hvalR⟩
          (fun a ha b hb ↦ hgpT a (by simp [ha]) b (by simp [hb])) (by omega)
        rcases hR_ih with ⟨hr'Val, hr'W, hr'Aff, hr'Ent⟩
        have hskR := deleteLayer3_skeleton_eq nMax p r
        cases htrR : (deleteLayer3 nMax p r).tree with
        | none =>
          rw [htrR] at hr'W hr'Aff hr'Ent
          dsimp only at hr'W hr'Aff hr'Ent
          refine ⟨hvalL, ?_, ?_, ?_⟩
          all_goals
            simp only [potential3D_eq, AugTree.skeleton_node, AugTree.sumAssocPot_node,
              imbalancePotential_node, height_node] at hr'W hr'Aff hr'Ent ⊢
            dsimp only [L] at hL2_sq hr'W hr'Aff hr'Ent ⊢
            have hmul : 10834 * logBound nMax ^ 2 * (1 + r.skeleton.height) ≤
                10834 * logBound nMax ^ 2 * (1 + max l.skeleton.height r.skeleton.height) :=
              Nat.mul_le_mul_left _ (Nat.add_le_add_left (le_max_right _ _) 1)
            have hd1 : 9 * logBound nMax ^ 2 *
                (l.skeleton.imbalancePotential + r.skeleton.imbalancePotential +
                  nodePotential l.skeleton.leafCount r.skeleton.leafCount) =
                9 * logBound nMax ^ 2 * l.skeleton.imbalancePotential +
                9 * logBound nMax ^ 2 * r.skeleton.imbalancePotential +
                9 * logBound nMax ^ 2 *
                  nodePotential l.skeleton.leafCount r.skeleton.leafCount := by ring
            have hd2 : 10834 * logBound nMax ^ 2 * (1 + r.skeleton.height) =
                10834 * logBound nMax ^ 2 * r.skeleton.height + 10834 * logBound nMax ^ 2 := by ring
            omega
        | some r' =>
          rw [htrR] at hr'Val hr'W hr'Aff hr'Ent hskR
          dsimp only at hr'W hr'Aff hr'Ent
          have hskR' : (LeafTree.deleteBB p r.skeleton).tree = some r'.skeleton := hskR.symm
          rw [ha'T]; dsimp only [Option.getD_some]
          have hr'_cnt := LeafTree.deleteBB_leafCount p r.skeleton; rw [hskR'] at hr'_cnt
          have hr'_bb := LeafTree.deleteBB_isBBQuarter p hbbT.2.1; rw [hskR'] at hr'_bb
          have hreb_sk_pot := LeafTree.rebalanceNode_potential (l := l.skeleton) (r := r'.skeleton)
            hbbT.1 hr'_bb (by omega) (by omega)
          rw [imbalancePotential_node] at hreb_sk_pot
          have hspec_all := LeafTree.deleteBB_spec p hbst_sk
          have htr_all : (LeafTree.deleteBB p (LeafTree.node l.skeleton r.skeleton)).tree =
              some (rebalanceNode l.skeleton r'.skeleton).1 := by
            rw [LeafTree.deleteBB_node_tree]; simp only [hle, ↓reduceIte, hskR']
          rw [htr_all] at hspec_all
          have hndLR' : (l.skeleton.toList ++ r'.skeleton.toList).Nodup := by
            rw [← rebalanceNode_toList]; exact isBST_nodup_gen hspec_all.1
          have hmemLR' : ∀ y, y ∈ l.skeleton.toList ++ r'.skeleton.toList ↔
              y ≠ p ∧ y ∈ l.skeleton.toList ++ r.skeleton.toList := fun y ↦ by
            rw [← rebalanceNode_toList, hspec_all.2.2.2 y, toList_node]
          have hmR := Nat.mul_le_mul_left (10834 * L ^ 2)
            (le_max_right l.skeleton.height r.skeleton.height)
          exact layer3_rebalance_combine (nMax := nMax) (l := l) (l' := l) (r := r) (r' := r')
            (assoc := assoc) (a' := a')
            (deleteLayer3 nMax p r).treeWork (deleteLayer3 nMax p r).affectedNodes
            (deleteLayer3 nMax p r).pointEntries (deleteLayer2 nMax p assoc).treeWork
            (deleteLayer2 nMax p assoc).affectedNodes (deleteLayer2 nMax p assoc).pointEntries
            hL2 hvalL hr'Val
            ⟨ha'BST, ha'BB, ha'Val, (List.perm_ext_iff_of_nodup hndA' hndLR').mpr
              (fun y ↦ by rw [ha'Mem, hmemLR'])⟩ hndLR'
            (fun a ha b hb hne ↦ (hgpT a (by simpa using ((hmemLR' a).mp ha).2)
              b (by simpa using ((hmemLR' b).mp hb).2) hne).2)
            hreb_sk_pot (nodePotential_sub_one_right_le hr'_cnt) ha'W ha'Aff ha'Ent
            (by change _ ≤ _ + 10834 * L ^ 2 * _; omega)
            (by change _ ≤ _ + 10834 * L ^ 2 * _; omega)
            (by change _ ≤ _ + 10834 * L ^ 2 * _; omega)
  obtain ⟨ht3'Val, ht3'W, ht3'Aff, ht3'Ent⟩ := hrec t3 hv hgp hn
  have hsk := deleteLayer3_skeleton_eq nMax p t3
  have hbst_sk : t3.skeleton.IsBST := isBST_squareLinearOrder_of_map 0 hv.1
  have hspec_sk := LeafTree.deleteBB_spec p hbst_sk
  have hbb_sk := LeafTree.deleteBB_isBBQuarter p hv.2.1
  have hH : t3.skeleton.height ≤ 3 * L :=
    le_trans (KineticRangeTree3D.height_le_three_mul_logBound hv.2.1)
      (Nat.mul_le_mul_left 3 (logBound_mono hn))
  have hmul : 10834 * L ^ 2 * t3.skeleton.height ≤ 32502 * L ^ 3 := by
    calc
      10834 * L ^ 2 * t3.skeleton.height ≤ 10834 * L ^ 2 * (3 * L) :=
        Nat.mul_le_mul_left _ hH
      _ = 32502 * L ^ 3 := by ring
  refine ⟨?_, le_trans ht3'W (Nat.add_le_add_left hmul _),
    le_trans ht3'Aff (Nat.add_le_add_left hmul _),
    le_trans ht3'Ent (Nat.add_le_add_left hmul _)⟩
  cases htr : (deleteLayer3 nMax p t3).tree with
  | none =>
    rw [htr] at hsk; simp only [Option.map_none] at hsk; rw [← hsk] at hspec_sk; exact hspec_sk
  | some t3' =>
    rw [htr] at ht3'Val hsk; simp only [Option.map_some] at hsk; rw [← hsk] at hspec_sk hbb_sk
    refine ⟨⟨?_, hbb_sk, ht3'Val⟩, fun y ↦ hspec_sk.2.2.2 y⟩
    apply isBST_map_of_squareLinearOrder 0 hspec_sk.1
    intro a ha b hb hne
    have ha' : a ∈ t3.skeleton.toList := ((hspec_sk.2.2.2 a).mp ha).2
    have hb' : b ∈ t3.skeleton.toList := ((hspec_sk.2.2.2 b).mp hb).2
    exact (hgp a ha' b hb' hne).1

/-! ### Dynamic Operations, Lemma 7 (`lem:updating_the_tree`), and Lemma 9 (`lem:update`) -/

/-- A dynamic update operation on the set of growing squares `P`. -/
inductive TreeOp where
  | insert (p : GrowingSquare)
  | delete (p : GrowingSquare)

/-- Set-level semantics of applying a single `TreeOp` to `P`. -/
noncomputable def applySetOp (op : TreeOp) (P : Finset GrowingSquare) : Finset GrowingSquare := by
  classical
  exact match op with
  | .insert p => insert p P
  | .delete p => P.erase p

theorem applySetOp_insert (p : GrowingSquare) (P : Finset GrowingSquare) :
    applySetOp (.insert p) P = (by classical exact insert p P) := by rfl

theorem applySetOp_delete (p : GrowingSquare) (P : Finset GrowingSquare) :
    applySetOp (.delete p) P = (by classical exact P.erase p) := by rfl

/-- Set-level semantics of executing a sequence of `TreeOp`s. -/
noncomputable def applySetOps : List TreeOp → Finset GrowingSquare → Finset GrowingSquare
  | [], P => P
  | op :: ops, P => applySetOps ops (applySetOp op P)

@[simp]
theorem applySetOps_nil (P : Finset GrowingSquare) : applySetOps [] P = P := by rfl

@[simp]
theorem applySetOps_cons (op : TreeOp) (ops : List TreeOp) (P : Finset GrowingSquare) :
    applySetOps (op :: ops) P = applySetOps ops (applySetOp op P) := by rfl

theorem applySetOps_append (l₁ l₂ : List TreeOp) (P : Finset GrowingSquare) :
    applySetOps (l₁ ++ l₂) P = applySetOps l₂ (applySetOps l₁ P) := by
  induction l₁ generalizing P with
  | nil => rfl
  | cons op rest ih => simp only [List.cons_append, applySetOps_cons, ih]

/-- Validity of an `Option Layer3Tree` representing a finite set `P`. -/
@[expose] def OptionTreeRepresents (T : Option Layer3Tree) (P : Finset GrowingSquare) : Prop :=
  match T with
  | none => P = ∅
  | some t => t.IsValid ∧ t.skeleton.toList.Perm P.toList

theorem optionTreeRepresents_none_iff {P : Finset GrowingSquare} :
    OptionTreeRepresents none P ↔ P = ∅ := by rfl

/-- Potential of an `Option Layer3Tree` (`0` when empty). -/
@[expose] def optionPotential3D (nMax : ℕ) : Option Layer3Tree → ℕ
  | none => 0
  | some t => potential3D nMax t

/-- Execute one dynamic insertion or deletion on an `Option Layer3Tree`. -/
noncomputable def applyTreeOp (nMax : ℕ) (op : TreeOp) (T : Option Layer3Tree) :
    DynamicStepResult Layer3Tree :=
  match op, T with
  | .insert p, none =>
    ⟨some (AugTree.leaf p (AugTree.leaf p (LeafTree.leaf p))), 1, 1, 1⟩
  | .insert p, some t => insertLayer3 nMax p t
  | .delete _, none => ⟨none, 1, 1, 1⟩
  | .delete p, some t => deleteLayer3 nMax p t

/-- Cumulative structural summary of running a sequence of dynamic operations `ops`. -/
structure DynamicRunSummary where
  /-- Final 3-layer `BB[1/4]` tree (`none` iff the final set is empty). -/
  finalTree : Option Layer3Tree
  /-- Total structural tree-update work across all operations (`lem:updating_the_tree`). -/
  totalTreeWork : ℕ
  /-- Total number of affected kinetic tournament nodes `∑ |X_i|` across all operations. -/
  totalAffectedNodes : ℕ
  /-- Total new `(node, square)` entries added to `∑ |P*_w|` across all operations. -/
  totalPointEntries : ℕ

/-- Execute a sequence of dynamic insertions and deletions on an `Option Layer3Tree`. -/
noncomputable def runTreeOps (nMax : ℕ) : List TreeOp → Option Layer3Tree → DynamicRunSummary
  | [], T => ⟨T, 0, 0, 0⟩
  | op :: ops, T =>
    let step := applyTreeOp nMax op T
    let rest := runTreeOps nMax ops step.tree
    ⟨rest.finalTree,
      step.treeWork + rest.totalTreeWork,
      step.affectedNodes + rest.totalAffectedNodes,
      step.pointEntries + rest.totalPointEntries⟩

/-- Predicate stating that every intermediate active set along `(P₀, ops)` stays in
`GeneralPosition` and has cardinality at most `nMax`. -/
def ValidOpSequence (nMax : ℕ) : Finset GrowingSquare → List TreeOp → Prop
  | P, [] => GeneralPosition P ∧ P.card ≤ nMax
  | P, op :: ops =>
    GeneralPosition P ∧ P.card ≤ nMax ∧ ValidOpSequence nMax (applySetOp op P) ops

theorem validOpSequence_nil_iff {nMax : ℕ} {P : Finset GrowingSquare} :
    ValidOpSequence nMax P [] ↔ GeneralPosition P ∧ P.card ≤ nMax := by rfl

theorem validOpSequence_cons_iff {nMax : ℕ} {P : Finset GrowingSquare}
    {op : TreeOp} {ops : List TreeOp} :
    ValidOpSequence nMax P (op :: ops) ↔
      GeneralPosition P ∧ P.card ≤ nMax ∧ ValidOpSequence nMax (applySetOp op P) ops := by rfl

theorem applyTreeOp_step (nMax : ℕ) (op : TreeOp) {T : Option Layer3Tree}
    {P : Finset GrowingSquare} (hrep : OptionTreeRepresents T P)
    (hgpP : GeneralPosition P) (hcardP : P.card ≤ nMax)
    (hgpNext : GeneralPosition (applySetOp op P)) :
    let step := applyTreeOp nMax op T
    OptionTreeRepresents step.tree (applySetOp op P) ∧
    2 * step.treeWork + optionPotential3D nMax step.tree ≤
      optionPotential3D nMax T + 32502 * (logBound nMax) ^ 3 ∧
    2 * step.affectedNodes + optionPotential3D nMax step.tree ≤
      optionPotential3D nMax T + 32502 * (logBound nMax) ^ 3 ∧
    2 * step.pointEntries + optionPotential3D nMax step.tree ≤
      optionPotential3D nMax T + 32502 * (logBound nMax) ^ 3 := by
  classical
  have hL2 : 2 ≤ logBound nMax := two_le_logBound nMax
  have hL3 : 8 ≤ (logBound nMax) ^ 3 := Nat.pow_le_pow_left hL2 3
  cases op with
  | insert p =>
    cases T with
    | none =>
      have hP0 : P = ∅ := hrep
      subst hP0
      have hval : Layer3Tree.IsValid (AugTree.leaf p (AugTree.leaf p (LeafTree.leaf p))) :=
        ⟨by simp [LeafTree.map_leaf], by simp [AugTree.skeleton_leaf],
          (AugTree.isValidAssoc_leaf_iff _ _ _).mpr
            ⟨by simp [LeafTree.map_leaf], by simp [AugTree.skeleton_leaf],
              (AugTree.isValidAssoc_leaf_iff _ _ _).mpr
                ⟨by simp [LeafTree.map_leaf], isBBQuarter_leaf p, by simp⟩, by simp⟩⟩
      have hpot0 : potential3D nMax (AugTree.leaf p (AugTree.leaf p (LeafTree.leaf p))) = 0 := by
        simp [potential3D_eq, potential2D_eq]
      refine ⟨⟨hval, ?_⟩, ?_, ?_, ?_⟩
      · simp [applySetOp]
      all_goals
        simp only [applyTreeOp, optionPotential3D, hpot0]
        omega
    | some t =>
      rcases hrep with ⟨hval, hperm⟩
      have hcnt : t.skeleton.leafCount ≤ nMax := by
        rw [← t.skeleton.toList_length, hperm.length_eq, Finset.length_toList]; exact hcardP
      have hgp_cons : ∀ a ∈ p :: t.skeleton.toList, ∀ b ∈ p :: t.skeleton.toList, a ≠ b →
          a.x ≠ b.x ∧ a.y ≠ b.y ∧ a.gammaCoord ≠ b.gammaCoord := by
        intro a ha b hb hne
        have ha' : a ∈ applySetOp (TreeOp.insert p) P := by
          simp only [applySetOp, Finset.mem_insert]
          rcases List.mem_cons.mp ha with rfl | h
          · exact Or.inl rfl
          · exact Or.inr (Finset.mem_toList.mp (hperm.mem_iff.mp h))
        have hb' : b ∈ applySetOp (TreeOp.insert p) P := by
          simp only [applySetOp, Finset.mem_insert]
          rcases List.mem_cons.mp hb with rfl | h
          · exact Or.inl rfl
          · exact Or.inr (Finset.mem_toList.mp (hperm.mem_iff.mp h))
        exact hgpNext a ha' b hb' hne
      obtain ⟨t', ht'T, ht'Val, ht'Mem, ht'W, ht'Aff, ht'Ent⟩ :=
        insertLayer3_spec nMax p hval hgp_cons hcnt
      have hnd' : t'.skeleton.toList.Nodup :=
        @isBST_nodup_gen GrowingSquare (squareLinearOrder 0) _
          (isBST_squareLinearOrder_of_map 0 ht'Val.1)
      have hperm' : t'.skeleton.toList.Perm (applySetOp (TreeOp.insert p) P).toList := by
        refine (List.perm_ext_iff_of_nodup hnd' (Finset.nodup_toList _)).mpr (fun y ↦ ?_)
        rw [ht'Mem y, Finset.mem_toList, hperm.mem_iff, Finset.mem_toList]
        simp [applySetOp]
      dsimp only [applyTreeOp, optionPotential3D]
      rw [ht'T]
      exact ⟨⟨ht'Val, hperm'⟩, ht'W, ht'Aff, ht'Ent⟩
  | delete p =>
    cases T with
    | none =>
      have hP0 : P = ∅ := hrep
      subst hP0
      refine ⟨by simp [applyTreeOp, OptionTreeRepresents, applySetOp], ?_, ?_, ?_⟩ <;>
        (simp only [applyTreeOp, optionPotential3D]; omega)
    | some t =>
      rcases hrep with ⟨hval, hperm⟩
      have hcnt : t.skeleton.leafCount ≤ nMax := by
        rw [← t.skeleton.toList_length, hperm.length_eq, Finset.length_toList]; exact hcardP
      have hgp_t : ∀ a ∈ t.skeleton.toList, ∀ b ∈ t.skeleton.toList, a ≠ b →
          a.x ≠ b.x ∧ a.y ≠ b.y ∧ a.gammaCoord ≠ b.gammaCoord := fun a ha b hb hne ↦
        hgpP a (Finset.mem_toList.mp (hperm.mem_iff.mp ha))
          b (Finset.mem_toList.mp (hperm.mem_iff.mp hb)) hne
      obtain ⟨hspec, hW, hAff, hEnt⟩ := deleteLayer3_spec nMax p hval hgp_t hcnt
      refine ⟨?_, hW, hAff, hEnt⟩
      change OptionTreeRepresents (deleteLayer3 nMax p t).tree (applySetOp (TreeOp.delete p) P)
      cases htr : (deleteLayer3 nMax p t).tree with
      | none =>
        rw [htr] at hspec
        change applySetOp (TreeOp.delete p) P = ∅
        ext y
        simp only [applySetOp, Finset.mem_erase, Finset.notMem_empty, iff_false, not_and]
        intro hne hy
        have hy_t : y ∈ [p] := hspec ▸ hperm.mem_iff.mpr (Finset.mem_toList.mpr hy)
        exact hne (List.mem_singleton.mp hy_t)
      | some t' =>
        rw [htr] at hspec
        rcases hspec with ⟨ht'Val, ht'Mem⟩
        have hnd' : t'.skeleton.toList.Nodup :=
          @isBST_nodup_gen GrowingSquare (squareLinearOrder 0) _
            (isBST_squareLinearOrder_of_map 0 ht'Val.1)
        refine ⟨ht'Val, (List.perm_ext_iff_of_nodup hnd' (Finset.nodup_toList _)).mpr (fun y ↦ ?_)⟩
        rw [ht'Mem y, Finset.mem_toList, hperm.mem_iff, Finset.mem_toList]
        simp [applySetOp]

/-- **Lemma 7 (`lem:updating_the_tree`, `main.tex:729-733`)**:
Starting from any balanced initial 3-layer `BB[1/4]` tree `T₀` with zero initial potential
(e.g., `none` for `P₀ = ∅` or `some (buildBalancedLayer3 ps hne)` for nonempty `P₀`), executing
any sequence of `m` insertions and deletions maintaining `GeneralPosition` and size `≤ nMax`:
1. Preserves `Layer3Tree.IsValid` (hence `KineticRangeTree3D.IsValid`) and exact set membership.
2. Performs at most `16251 * m * (logBound nMax)^3` total tree-update work (`O(log^3 n)` amortized).
3. Affects at most `16251 * m * (logBound nMax)^3` total kinetic tournament nodes `∑ |X_i|`.
4. Contributes at most `16251 * m * (logBound nMax)^3` new point-node entries to `∑ |P*_w|`. -/
theorem lemma_updating_the_tree {nMax : ℕ} {P₀ : Finset GrowingSquare} {T₀ : Option Layer3Tree}
    (hrep₀ : OptionTreeRepresents T₀ P₀) (hpot₀ : optionPotential3D nMax T₀ = 0)
    {ops : List TreeOp} (hvalid : ValidOpSequence nMax P₀ ops) :
    let run := runTreeOps nMax ops T₀
    OptionTreeRepresents run.finalTree (applySetOps ops P₀) ∧
    run.totalTreeWork ≤ 16251 * ops.length * (logBound nMax) ^ 3 ∧
    run.totalAffectedNodes ≤ 16251 * ops.length * (logBound nMax) ^ 3 ∧
    run.totalPointEntries ≤ 16251 * ops.length * (logBound nMax) ^ 3 := by
  have htel : ∀ (ops : List TreeOp) (P : Finset GrowingSquare) (T : Option Layer3Tree),
      OptionTreeRepresents T P → ValidOpSequence nMax P ops →
      let run := runTreeOps nMax ops T
      OptionTreeRepresents run.finalTree (applySetOps ops P) ∧
      2 * run.totalTreeWork + optionPotential3D nMax run.finalTree ≤
        optionPotential3D nMax T + 32502 * ops.length * (logBound nMax) ^ 3 ∧
      2 * run.totalAffectedNodes + optionPotential3D nMax run.finalTree ≤
        optionPotential3D nMax T + 32502 * ops.length * (logBound nMax) ^ 3 ∧
      2 * run.totalPointEntries + optionPotential3D nMax run.finalTree ≤
        optionPotential3D nMax T + 32502 * ops.length * (logBound nMax) ^ 3 := by
    intro ops
    induction ops with
    | nil =>
      intro P T hrep _
      exact ⟨hrep, by simp [runTreeOps], by simp [runTreeOps], by simp [runTreeOps]⟩
    | cons op rest ih =>
      intro P T hrep hval
      rcases hval with ⟨hgpP, hcardP, hvalNext⟩
      have hgpNext : GeneralPosition (applySetOp op P) := by
        cases rest with
        | nil => exact hvalNext.1
        | cons _ _ => exact hvalNext.1
      have hstep := applyTreeOp_step nMax op hrep hgpP hcardP hgpNext
      have hih := ih (applySetOp op P) (applyTreeOp nMax op T).tree hstep.1 hvalNext
      refine ⟨hih.1, ?_, ?_, ?_⟩
      all_goals
        simp only [runTreeOps, List.length_cons]
        have := hstep.2.1; have := hstep.2.2.1; have := hstep.2.2.2
        have := hih.2.1; have := hih.2.2.1; have := hih.2.2.2
        linarith
  obtain ⟨hrepF, hW, hAff, hEnt⟩ := htel ops P₀ T₀ hrep₀ hvalid
  rw [hpot₀, zero_add] at hW hAff hEnt
  have h2x : 32502 * ops.length * (logBound nMax) ^ 3 =
      2 * (16251 * ops.length * (logBound nMax) ^ 3) := by ring
  exact ⟨hrepF, by omega, by omega, by omega⟩

/-! ### Constant-Time Ancestor Test (`obs:ancestor_testing`) and Lemma 9 (`lem:update`) -/

/-- **Constant-Time Ancestor Test for 3D Linking Certificates (`main.tex:783-799`)**:
For valid 3D trees `TL, TR` and valid nodes `w = (u, v, k) ∈ TL` and `z = (u', v', k') ∈ TR`,
`HasLinkingCert TL TR w z` holds iff the 3 right-ray constant-time `parentMin` checks of
Observation 8 (`observation_ancestor_testing_open`) hold at `w` against `m̄_z` AND the 3 left-ray
constant-time `parentMax` checks (`observation_ancestor_testing_left_open`) hold at `z` against
`m_w`. -/
theorem hasLinkingCert_iff_ancestor_test {TL TR : KineticRangeTree3D}
    (hTL : TL.IsValid) (hTR : TR.IsValid) {w z : KineticNode3D}
    {sU sV sK rU rV rK : LeafTree GrowingSquare}
    (hsU : TL.primary.subtreeAt w.1 = some sU)
    (hsV : (TL.secondary w.1).subtreeAt w.2.1 = some sV)
    (hsK : (TL.ternary w.1 w.2.1).subtreeAt w.2.2 = some sK)
    (hrU : TR.primary.subtreeAt z.1 = some rU)
    (hrV : (TR.secondary z.1).subtreeAt z.2.1 = some rV)
    (hrK : (TR.ternary z.1 z.2.1).subtreeAt z.2.2 = some rK) :
    HasLinkingCert TL TR w z ↔
      (TR.mUpper z 0 < (sU.map (·.x)).minLeaf ∧
        parentMin (TL.primary.map (·.x)) w.1 ≤ (TR.mUpper z 0 : WithBot ℝ)) ∧
      (TR.mUpper z 1 < (sV.map (·.y)).minLeaf ∧
        parentMin ((TL.secondary w.1).map (·.y)) w.2.1 ≤ (TR.mUpper z 1 : WithBot ℝ)) ∧
      (TR.mUpper z 2 < (sK.map (·.gammaCoord)).minLeaf ∧
        parentMin ((TL.ternary w.1 w.2.1).map (·.gammaCoord)) w.2.2 ≤
          (TR.mUpper z 2 : WithBot ℝ)) ∧
      ((rU.map (·.x)).maxLeaf < TL.mLower w 0 ∧
        (TL.mLower w 0 : WithTop ℝ) ≤ parentMax (TR.primary.map (·.x)) z.1) ∧
      ((rV.map (·.y)).maxLeaf < TL.mLower w 1 ∧
        (TL.mLower w 1 : WithTop ℝ) ≤ parentMax ((TR.secondary z.1).map (·.y)) z.2.1) ∧
      ((rK.map (·.gammaCoord)).maxLeaf < TL.mLower w 2 ∧
        (TL.mLower w 2 : WithTop ℝ) ≤
          parentMax ((TR.ternary z.1 z.2.1).map (·.gammaCoord)) z.2.2) := by
  have hs1 : (TL.primary.map (·.x)).subtreeAt w.1 = some (sU.map (·.x)) := by
    rw [LeafTree.subtreeAt_map, hsU]; rfl
  have hs2 : ((TL.secondary w.1).map (·.y)).subtreeAt w.2.1 = some (sV.map (·.y)) := by
    rw [LeafTree.subtreeAt_map, hsV]; rfl
  have hs3 : ((TL.ternary w.1 w.2.1).map (·.gammaCoord)).subtreeAt w.2.2 =
      some (sK.map (·.gammaCoord)) := by
    rw [LeafTree.subtreeAt_map, hsK]; rfl
  have hr1 : (TR.primary.map (·.x)).subtreeAt z.1 = some (rU.map (·.x)) := by
    rw [LeafTree.subtreeAt_map, hrU]; rfl
  have hr2 : ((TR.secondary z.1).map (·.y)).subtreeAt z.2.1 = some (rV.map (·.y)) := by
    rw [LeafTree.subtreeAt_map, hrV]; rfl
  have hr3 : ((TR.ternary z.1 z.2.1).map (·.gammaCoord)).subtreeAt z.2.2 =
      some (rK.map (·.gammaCoord)) := by
    rw [LeafTree.subtreeAt_map, hrK]; rfl
  have hL1 := observation_ancestor_testing_open hTL.1 hs1 (TR.mUpper z 0)
  have hL2 := observation_ancestor_testing_open (hTL.2.2.1 w.1 sU hsU).1 hs2 (TR.mUpper z 1)
  have hL3 := observation_ancestor_testing_open
    (hTL.2.2.2 w.1 sU hsU w.2.1 sV hsV).1 hs3 (TR.mUpper z 2)
  have hR1 := observation_ancestor_testing_left_open hTR.1 hr1 (TL.mLower w 0)
  have hR2 := observation_ancestor_testing_left_open (hTR.2.2.1 z.1 rU hrU).1 hr2 (TL.mLower w 1)
  have hR3 := observation_ancestor_testing_left_open
    (hTR.2.2.2 z.1 rU hrU z.2.1 rV hrV).1 hr3 (TL.mLower w 2)
  rw [hasLinkingCert_iff_canonicalCovers, hL1, hL2, hL3, hR1, hR2, hR3]

/-- Concrete full update cost for one dynamic operation on `(T^L, T^R)`:
- tree update work on `T^L` and `T^R` (`lem:updating_the_tree`), plus
- for every affected node in `T^L` (resp. `T^R`), querying the opposite tree's
  `≤ 27 * (logBound nMax)^3` canonical-cover candidates (`card_canonicalCoverNodesR_le` /
  `card_canonicalCoverNodesL_le`), testing each candidate in `6` constant-time comparisons
  (`hasLinkingCert_iff_ancestor_test`), and inserting/deleting each new certificate in the global
  event queue in `2 * logBound nMax` time (`main.tex:776-826`). -/
def fullUpdateStepCost (nMax : ℕ) (stepL stepR : DynamicStepResult Layer3Tree) : ℕ :=
  let L := logBound nMax
  stepL.treeWork + stepR.treeWork +
    (stepL.affectedNodes + stepR.affectedNodes) * (27 * L ^ 3 * (6 + 2 * L))

/-- Cumulative result of executing a sequence of dynamic operations on the paired `(T^L, T^R)`
data structure. -/
structure PairedRunSummary where
  /-- Final `T^L` tree (`none` iff final set is empty). -/
  finalTL : Option Layer3Tree
  /-- Final `T^R` tree (`none` iff final set is empty). -/
  finalTR : Option Layer3Tree
  /-- Total affected nodes across both `T^L` and `T^R`. -/
  totalAffectedNodes : ℕ
  /-- Total new point-node entries contributed to `∑ |P*_w|` across both `T^L` and `T^R`. -/
  totalPointEntries : ℕ
  /-- Total full update time (trees + linking certificates + global event queue). -/
  totalUpdateWork : ℕ

/-- Execute a sequence of dynamic insertions and deletions on `(T^L, T^R)`. -/
noncomputable def runPairedOps (nMax : ℕ) :
    List TreeOp → Option Layer3Tree → Option Layer3Tree → PairedRunSummary
  | [], TL, TR => ⟨TL, TR, 0, 0, 0⟩
  | op :: ops, TL, TR =>
    let stepL := applyTreeOp nMax op TL
    let stepR := applyTreeOp nMax op TR
    let rest := runPairedOps nMax ops stepL.tree stepR.tree
    ⟨rest.finalTL, rest.finalTR,
      stepL.affectedNodes + stepR.affectedNodes + rest.totalAffectedNodes,
      stepL.pointEntries + stepR.pointEntries + rest.totalPointEntries,
      fullUpdateStepCost nMax stepL stepR + rest.totalUpdateWork⟩

private theorem runPairedOps_eq_components (nMax : ℕ) (ops : List TreeOp)
    (TL TR : Option Layer3Tree) :
    let pr := runPairedOps nMax ops TL TR
    let rL := runTreeOps nMax ops TL
    let rR := runTreeOps nMax ops TR
    pr.finalTL = rL.finalTree ∧
    pr.finalTR = rR.finalTree ∧
    pr.totalAffectedNodes = rL.totalAffectedNodes + rR.totalAffectedNodes ∧
    pr.totalPointEntries = rL.totalPointEntries + rR.totalPointEntries ∧
    pr.totalUpdateWork = rL.totalTreeWork + rR.totalTreeWork +
      (rL.totalAffectedNodes + rR.totalAffectedNodes) *
        (27 * (logBound nMax) ^ 3 * (6 + 2 * logBound nMax)) := by
  induction ops generalizing TL TR with
  | nil => simp [runPairedOps, runTreeOps]
  | cons op rest ih =>
    simp only [runPairedOps, runTreeOps, fullUpdateStepCost]
    have h := ih (applyTreeOp nMax op TL).tree (applyTreeOp nMax op TR).tree
    refine ⟨h.1, h.2.1, ?_, ?_, ?_⟩
    · rw [h.2.2.1]; ring
    · rw [h.2.2.2.1]; ring
    · rw [h.2.2.2.2]; ring

/-- **Lemma 9 (`lem:update`, `main.tex:812-816`)**:
Executing any sequence of `m` insertions and deletions on `(T^L, T^R)` starting from zero-potential
balanced trees (e.g. `none` for `P₀ = ∅`, or `some (buildBalancedLayer3 ps hne)` for nonempty `P₀`)
while keeping the active set in `GeneralPosition` of size `≤ nMax`:
1. Preserves `Layer3Tree.IsValid` (hence `KineticRangeTree3D.IsValid`) and exact membership on both
   `T^L` and `T^R`.
2. Affects at most `32502 * m * (logBound nMax)^3` total kinetic tournament nodes across `T^L, T^R`,
   and contributes at most `32502 * m * (logBound nMax)^3` total new `(node, square)` entries to
   `∑ |P*_w|`.
3. Takes at most `4390000 * m * (logBound nMax)^7` total update time — i.e., `O(log^7 n)` amortized
   time per insertion or deletion (including tree rebalancing, linking-certificate computation via
   Observation 8, and priority-queue maintenance). -/
theorem lemma_update {nMax : ℕ} {P₀ : Finset GrowingSquare} {TL₀ TR₀ : Option Layer3Tree}
    (hrepL : OptionTreeRepresents TL₀ P₀) (hrepR : OptionTreeRepresents TR₀ P₀)
    (hpotL : optionPotential3D nMax TL₀ = 0) (hpotR : optionPotential3D nMax TR₀ = 0)
    {ops : List TreeOp} (hvalid : ValidOpSequence nMax P₀ ops) :
    let pr := runPairedOps nMax ops TL₀ TR₀
    OptionTreeRepresents pr.finalTL (applySetOps ops P₀) ∧
    OptionTreeRepresents pr.finalTR (applySetOps ops P₀) ∧
    pr.totalAffectedNodes ≤ 32502 * ops.length * (logBound nMax) ^ 3 ∧
    pr.totalPointEntries ≤ 32502 * ops.length * (logBound nMax) ^ 3 ∧
    pr.totalUpdateWork ≤ 4390000 * ops.length * (logBound nMax) ^ 7 := by
  have hL := lemma_updating_the_tree hrepL hpotL hvalid
  have hR := lemma_updating_the_tree hrepR hpotR hvalid
  have hcomp := runPairedOps_eq_components nMax ops TL₀ TR₀
  set L := logBound nMax
  have hL2 : 2 ≤ L := two_le_logBound nMax
  have h6_2L : 6 + 2 * L ≤ 5 * L := by omega
  have hfactor : 27 * L ^ 3 * (6 + 2 * L) ≤ 135 * L ^ 4 := by
    calc
      27 * L ^ 3 * (6 + 2 * L) ≤ 27 * L ^ 3 * (5 * L) := Nat.mul_le_mul_left _ h6_2L
      _ = 135 * L ^ 4 := by ring
  have h2s : 16251 * ops.length * L ^ 3 + 16251 * ops.length * L ^ 3 =
      32502 * ops.length * L ^ 3 := by ring
  refine ⟨hcomp.1 ▸ hL.1, hcomp.2.1 ▸ hR.1, ?_, ?_, ?_⟩
  · rw [hcomp.2.2.1]; omega
  · rw [hcomp.2.2.2.1]; omega
  · rw [hcomp.2.2.2.2]
    have haff : (runTreeOps nMax ops TL₀).totalAffectedNodes +
        (runTreeOps nMax ops TR₀).totalAffectedNodes ≤ 32502 * ops.length * L ^ 3 := by omega
    have hmul : ((runTreeOps nMax ops TL₀).totalAffectedNodes +
        (runTreeOps nMax ops TR₀).totalAffectedNodes) * (27 * L ^ 3 * (6 + 2 * L)) ≤
        (32502 * ops.length * L ^ 3) * (135 * L ^ 4) := Nat.mul_le_mul haff hfactor
    have hEq : (32502 * ops.length * L ^ 3) * (135 * L ^ 4) = 4387770 * ops.length * L ^ 7 := by
      ring
    have hL4 : 16 ≤ L ^ 4 := Nat.pow_le_pow_left hL2 4
    have htw_tight : (runTreeOps nMax ops TL₀).totalTreeWork +
        (runTreeOps nMax ops TR₀).totalTreeWork ≤ 2032 * ops.length * L ^ 7 := by
      have h1 : (runTreeOps nMax ops TL₀).totalTreeWork +
          (runTreeOps nMax ops TR₀).totalTreeWork ≤ 32502 * ops.length * L ^ 3 := by omega
      have h2 : 32502 * ops.length * L ^ 3 ≤ 2032 * ops.length * (L ^ 3 * 16) := by
        have : 32502 * ops.length * L ^ 3 ≤ (2032 * 16) * ops.length * L ^ 3 :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide))
        linarith
      have h3 : 2032 * ops.length * (L ^ 3 * 16) ≤ 2032 * ops.length * (L ^ 3 * L ^ 4) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hL4)
      have h4 : 2032 * ops.length * (L ^ 3 * L ^ 4) = 2032 * ops.length * L ^ 7 := by ring
      omega
    have hsum7 : 2032 * ops.length * L ^ 7 + 4387770 * ops.length * L ^ 7 ≤
        4390000 * ops.length * L ^ 7 := by
      have : 2032 * ops.length * L ^ 7 + 4387770 * ops.length * L ^ 7 =
          4389802 * ops.length * L ^ 7 := by ring
      rw [this]
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide))
    omega

end Papers.arxiv_1706_10195
