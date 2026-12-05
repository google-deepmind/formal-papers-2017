module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anumat Srivastava, "On winning strategies
   for Banach-Mazur games", arXiv:1710.02229 (v2), https://arxiv.org/abs/1710.02229. Original
   paper copyright (c) 2017 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Topology.Baire.BanachCategory
public import PaperLib.Topology.Baire.BanachMazurGame
public import Mathlib.Topology.Instances.Real.Lemmas

import PaperLib.Topology.Baire.StrongChoquet
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Data.Rat.Encodable
import Mathlib.Topology.Instances.Irrational

/-!
# Banach–Mazur Games, Strategies, and Baire Category Necessary Conditions

This module formalizes Sections 2 and 3 of Anumat Srivastava's *On winning strategies for
Banach-Mazur games* (`arXiv:1710.02229v2`) under standard Lean axioms, building on the canonical
topological game and category infrastructure in `PaperLib.Topology.Baire`.

We formalize infinite plays of the Banach–Mazur game $BM(X)$ (`BanachMazurPlay`) together with
concrete winning plays for both players on $\mathbb{R}$, prove the equivalence between full-history
first-mover strategies (`FullHistoryFirstStrategy`) and opponent-move strategies
(`TopologicalSpace.ChoquetPlayerOneStrategy`), connect both first-mover and second-mover strategies
directly to `BanachMazurPlay`, establish the existence of winning strategies for Alice on meagre
spaces under both turn-order conventions together with explicit metric counterexamples clarifying
the proof steps, prove the disjoint dense shrinking-open subcollection lemma via Zorn's lemma, and
derive the nonexistence of winning strategies for Alice on Baire spaces directly from that lemma
alongside a subspace of $\mathbb{R}$ separating first-mover and second-mover solvability.

## Main declarations

- Plays and outcomes of $BM(X)$:
  `BanachMazurPlay`, `BanachMazurPlay.U_antitone`, `BanachMazurPlay.V_antitone`,
  `BanachMazurPlay.iInter_V_eq_iInter_U`, `BanachMazurPlay.BobWins`,
  `BanachMazurPlay.bobWins_def`, `BanachMazurPlay.bobWins_iff`,
  `BanachMazurPlay.bobWins_iff_iInter_U_nonempty`, `BanachMazurPlay.AliceWins`,
  `BanachMazurPlay.aliceWins_def`, `BanachMazurPlay.aliceWins_iff`,
  `BanachMazurPlay.aliceWins_iff_iInter_U_eq_empty`,
  `BanachMazurPlay.aliceWins_iff_not_bobWins`, `BanachMazurPlay.bobWins_iff_not_aliceWins`,
  `shrinkingPlayReal`, `bobWins_shrinkingPlayReal`, `shiftingPlayReal`,
  `aliceWins_shiftingPlayReal`.
- Full-history reduction and play bridges:
  `FullHistoryFirstStrategy`, `FullHistoryFirstStrategy.historyOfOpponent`,
  `FullHistoryFirstStrategy.historyOfOpponent_def`,
  `FullHistoryFirstStrategy.historyOfOpponent_nil`,
  `FullHistoryFirstStrategy.historyOfOpponent_append_singleton`,
  `FullHistoryFirstStrategy.IsWinning`, `FullHistoryFirstStrategy.isWinning_def`,
  `FullHistoryFirstStrategy.isWinning_iff`, `FullHistoryFirstStrategy.toOpponentOnly`,
  `FullHistoryFirstStrategy.toOpponentOnly_move`, `FullHistoryFirstStrategy.ofOpponentOnly`,
  `FullHistoryFirstStrategy.isWinning_toOpponentOnly_iff`,
  `FullHistoryFirstStrategy.isWinning_ofOpponentOnly_iff`,
  `exists_winning_fullHistoryFirstStrategy_iff`, `firstMoverPlay`,
  `firstMoverPlay_U`, `firstMoverPlay_V`, `isWinning_firstMover_iff_aliceWins`,
  `secondMoverPlay`, `secondMoverPlay_U`, `secondMoverPlay_V`,
  `isWinningFor_empty_iff_secondMoverPlay_aliceWins`, `isWinning_iff_secondMoverPlay_bobWins`.
- Meagre spaces and proof-step counterexamples:
  `alice_hasWinningSecondMoverStrategy_of_isMeagre`,
  `hasWinningSecondMoverStrategy_iff_isMeagre_univ`,
  `alice_hasWinningFirstMoverStrategy_of_isMeagre`,
  `isMeagre_univ_and_not_countable_rat_prod_real`, `invSuccSet`, `invSuccSet_def`,
  `mem_invSuccSet_iff`, `isNowhereDense_range_inv_succ_and_not_isOpen_sdiff`.
- Disjoint dense shrinking-open subcollections:
  `nonemptyOpenSubsets`, `nonemptyOpenSubsets_def`, `mem_nonemptyOpenSubsets_iff`,
  `exists_pairwiseDisjoint_subset_range_dense`,
  `exists_pairwiseDisjoint_subset_range_dense_of_nonempty`.
- Baire spaces, turn-order separation, and Euclidean/rational benchmarks:
  `not_exists_winning_firstMoverStrategy_of_baireSpace`,
  `baireSpace_iff_not_exists_winning_firstMoverStrategy`,
  `not_hasWinningSecondMoverStrategy_of_baireSpace`, `MixedCategorySet`, `mixedCategorySet_def`,
  `mem_mixedCategorySet_iff`, `MixedCategoryReal`, `instNonemptyMixedCategoryReal`,
  `exists_winning_firstMoverStrategy_mixedCategoryReal`,
  `not_baireSpace_mixedCategoryReal`, `not_isMeagre_univ_mixedCategoryReal`,
  `not_hasWinningSecondMoverStrategy_mixedCategoryReal`, `not_alice_wins_real`, `alice_wins_rat`.

## Source correspondence

- Section 2, Definition 2.1 (lines 117–126): `BanachMazurPlay`, `BanachMazurPlay.U_antitone`,
  `BanachMazurPlay.V_antitone`, `BanachMazurPlay.iInter_V_eq_iInter_U`,
  `BanachMazurPlay.BobWins`, `BanachMazurPlay.bobWins_def`, `BanachMazurPlay.bobWins_iff`,
  `BanachMazurPlay.bobWins_iff_iInter_U_nonempty`, `BanachMazurPlay.AliceWins`,
  `BanachMazurPlay.aliceWins_def`, `BanachMazurPlay.aliceWins_iff`,
  `BanachMazurPlay.aliceWins_iff_iInter_U_eq_empty`,
  `BanachMazurPlay.aliceWins_iff_not_bobWins`, `BanachMazurPlay.bobWins_iff_not_aliceWins`,
  `shrinkingPlayReal`, `bobWins_shrinkingPlayReal`, `shiftingPlayReal`,
  `aliceWins_shiftingPlayReal`.
- Section 3, strategy definitions and convention `(*)` (lines 128–138):
  `FullHistoryFirstStrategy`, `FullHistoryFirstStrategy.historyOfOpponent`,
  `FullHistoryFirstStrategy.historyOfOpponent_def`,
  `FullHistoryFirstStrategy.historyOfOpponent_nil`,
  `FullHistoryFirstStrategy.historyOfOpponent_append_singleton`,
  `FullHistoryFirstStrategy.IsWinning`, `FullHistoryFirstStrategy.isWinning_def`,
  `FullHistoryFirstStrategy.isWinning_iff`, `FullHistoryFirstStrategy.toOpponentOnly`,
  `FullHistoryFirstStrategy.toOpponentOnly_move`, `FullHistoryFirstStrategy.ofOpponentOnly`,
  `FullHistoryFirstStrategy.isWinning_toOpponentOnly_iff`,
  `FullHistoryFirstStrategy.isWinning_ofOpponentOnly_iff`,
  `exists_winning_fullHistoryFirstStrategy_iff`, `firstMoverPlay`,
  `firstMoverPlay_U`, `firstMoverPlay_V`, `isWinning_firstMover_iff_aliceWins`,
  `secondMoverPlay`, `secondMoverPlay_U`, `secondMoverPlay_V`,
  `isWinningFor_empty_iff_secondMoverPlay_aliceWins`, `isWinning_iff_secondMoverPlay_bobWins`.
- Section 3, Theorem 3.1 (lines 140–148):
  `alice_hasWinningSecondMoverStrategy_of_isMeagre`,
  `hasWinningSecondMoverStrategy_iff_isMeagre_univ`,
  `alice_hasWinningFirstMoverStrategy_of_isMeagre`.
- Section 3, Lemma 3.2 (lines 153–155): `nonemptyOpenSubsets`, `nonemptyOpenSubsets_def`,
  `mem_nonemptyOpenSubsets_iff`, `exists_pairwiseDisjoint_subset_range_dense`,
  `exists_pairwiseDisjoint_subset_range_dense_of_nonempty`.
- Section 3, Theorem 3.3 and intended-domain benchmarks (lines 158–171):
  `not_exists_winning_firstMoverStrategy_of_baireSpace`,
  `baireSpace_iff_not_exists_winning_firstMoverStrategy`,
  `not_hasWinningSecondMoverStrategy_of_baireSpace`, `not_alice_wins_real`, `alice_wins_rat`.

## Formalization notes

1. **Proof of Theorem 3.1 (lines 145–147 of `arXiv:1710.02229v2`)**: Line 145 writes a meagre
   space $X$ as a countable union of nowhere-dense singletons $\bigcup_{n=1}^\infty \{x_n\}$ and
   line 146 sets $V_k = U_k \setminus \{x_k\}$. First, a topological (even metric) space that is
   meagre in itself need not be countable: `isMeagre_univ_and_not_countable_rat_prod_real` shows
   that $\mathbb{Q} \times \mathbb{R}$ is meagre in itself yet uncountable. Second, for a general
   nowhere-dense subset $E_n \subseteq X$, subtracting $E_n$ rather than $\overline{E_n}$ need not
   leave $V_n$ open: `isNowhereDense_range_inv_succ_and_not_isOpen_sdiff` shows that
   $E = \{1/(n+1) \mid n \in \mathbb{N}\} \subseteq \mathbb{R}$ is nowhere dense while
   $(-1, 1) \setminus E$ is not open. Both `alice_hasWinningSecondMoverStrategy_of_isMeagre` and
   `alice_hasWinningFirstMoverStrategy_of_isMeagre` repair the proof by decomposing
   $X = \bigcup_{n \in \mathbb{N}} E_n$ into general nowhere-dense sets and intersecting with the
   dense open sets $X \setminus \overline{E_n}$.
2. **Turn-order shift between Definition 2.1 (lines 118–125) and Section 3 (lines 134–137,
   158–170 of `arXiv:1710.02229v2`)**: Definition 2.1 assigns the opening move $U_0$ to Bob and
   each response $V_n \subseteq U_n$ to Alice (winning when $\bigcap_{n=0}^\infty V_n = \emptyset$),
   whereas Section 3 defines strategies with opening move $U_0 = \sigma(\emptyset)$ and proves
   Theorem 3.3 taking $\sigma$ to be Alice's first-mover strategy. On the nonempty metric subspace
   `MixedCategoryReal` ($ (-\infty, 0] \cup ((1, \infty) \cap \mathbb{Q}) \subseteq \mathbb{R}$),
   `exists_winning_firstMoverStrategy_mixedCategoryReal` and
   `not_hasWinningSecondMoverStrategy_mixedCategoryReal` show that first-mover Alice has a winning
   strategy while second-mover Alice does not. Both conventions are formalized explicitly here.
-/

public section

open Filter Set Topology TopologicalSpace

namespace Papers.arxiv_1710_02229

/-! ### Plays and outcomes of the Banach–Mazur game -/

/-- A complete play $(U_n, V_n)_{n \in \mathbb{N}}$ of the Banach–Mazur game $BM(X)$ on a
topological space $X$: Bob and Alice alternate nonempty open subsets satisfying
$U_0 \supseteq V_0 \supseteq U_1 \supseteq V_1 \supseteq \cdots$. -/
@[ext]
structure BanachMazurPlay (X : Type*) [TopologicalSpace X] where
  /-- Bob's sequence of open moves $U_0, U_1, \ldots$ in $X$. -/
  U : ℕ → Opens X
  /-- Alice's sequence of open moves $V_0, V_1, \ldots$ in $X$. -/
  V : ℕ → Opens X
  /-- Every open move $U_n$ chosen by Bob is nonempty. -/
  U_nonempty : ∀ n, (U n : Set X).Nonempty
  /-- Every open move $V_n$ chosen by Alice is nonempty. -/
  V_nonempty : ∀ n, (V n : Set X).Nonempty
  /-- At each round $n \ge 0$, Alice's move satisfies $V_n \subseteq U_n$. -/
  V_le_U : ∀ n, V n ≤ U n
  /-- At each round $n + 1 \ge 1$, Bob's move satisfies $U_{n + 1} \subseteq V_n$. -/
  U_succ_le_V : ∀ n, U (n + 1) ≤ V n

namespace BanachMazurPlay

variable {X : Type*} [TopologicalSpace X]

/-- Bob's sequence of moves $(U_n)_{n \in \mathbb{N}}$ in a Banach–Mazur play is antitone. -/
theorem U_antitone (p : BanachMazurPlay X) : Antitone p.U :=
  antitone_nat_of_succ_le fun n ↦ (p.U_succ_le_V n).trans (p.V_le_U n)

/-- Alice's sequence of moves $(V_n)_{n \in \mathbb{N}}$ in a Banach–Mazur play is antitone. -/
theorem V_antitone (p : BanachMazurPlay X) : Antitone p.V :=
  antitone_nat_of_succ_le fun n ↦ (p.V_le_U (n + 1)).trans (p.U_succ_le_V n)

/-- In any Banach–Mazur play, the intersection of Alice's open moves coincides with the
intersection of Bob's open moves. -/
theorem iInter_V_eq_iInter_U (p : BanachMazurPlay X) :
    (⋂ n, (p.V n : Set X)) = ⋂ n, (p.U n : Set X) :=
  Subset.antisymm (iInter_mono fun n ↦ p.V_le_U n) fun _ hx ↦
    mem_iInter.mpr fun n ↦ p.U_succ_le_V n (mem_iInter.mp hx (n + 1))

/-- Bob wins a Banach–Mazur play $p$ when $\bigcap_{n \in \mathbb{N}} V_n$ is nonempty. -/
def BobWins (p : BanachMazurPlay X) : Prop :=
  (⋂ n, (p.V n : Set X)).Nonempty

/-- Definitional expansion of `BanachMazurPlay.BobWins`. -/
lemma bobWins_def (p : BanachMazurPlay X) :
    p.BobWins = (⋂ n, (p.V n : Set X)).Nonempty := by
  rfl

/-- Logical characterization of `BanachMazurPlay.BobWins`. -/
@[simp, grind =]
lemma bobWins_iff {p : BanachMazurPlay X} :
    p.BobWins ↔ (⋂ n, (p.V n : Set X)).Nonempty :=
  Iff.rfl

/-- Bob wins a Banach–Mazur play if and only if $\bigcap_{n \in \mathbb{N}} U_n$ is nonempty. -/
theorem bobWins_iff_iInter_U_nonempty {p : BanachMazurPlay X} :
    p.BobWins ↔ (⋂ n, (p.U n : Set X)).Nonempty := by
  rw [bobWins_iff, p.iInter_V_eq_iInter_U]

/-- Alice wins a Banach–Mazur play $p$ when $\bigcap_{n \in \mathbb{N}} V_n = \emptyset$. -/
def AliceWins (p : BanachMazurPlay X) : Prop :=
  (⋂ n, (p.V n : Set X)) = ∅

/-- Definitional expansion of `BanachMazurPlay.AliceWins`. -/
lemma aliceWins_def (p : BanachMazurPlay X) :
    p.AliceWins = ((⋂ n, (p.V n : Set X)) = ∅) := by
  rfl

/-- Logical characterization of `BanachMazurPlay.AliceWins`. -/
@[simp, grind =]
lemma aliceWins_iff {p : BanachMazurPlay X} :
    p.AliceWins ↔ (⋂ n, (p.V n : Set X)) = ∅ :=
  Iff.rfl

/-- Alice wins a Banach–Mazur play if and only if $\bigcap_{n \in \mathbb{N}} U_n = \emptyset$. -/
theorem aliceWins_iff_iInter_U_eq_empty {p : BanachMazurPlay X} :
    p.AliceWins ↔ (⋂ n, (p.U n : Set X)) = ∅ := by
  rw [aliceWins_iff, p.iInter_V_eq_iInter_U]

/-- Alice wins a Banach–Mazur play if and only if Bob does not win. -/
theorem aliceWins_iff_not_bobWins {p : BanachMazurPlay X} :
    p.AliceWins ↔ ¬ p.BobWins := by
  rw [aliceWins_iff, bobWins_iff, not_nonempty_iff_eq_empty]

/-- Bob wins a Banach–Mazur play if and only if Alice does not win. -/
theorem bobWins_iff_not_aliceWins {p : BanachMazurPlay X} :
    p.BobWins ↔ ¬ p.AliceWins := by
  rw [bobWins_iff, aliceWins_iff, nonempty_iff_ne_empty]

end BanachMazurPlay

/-- Concrete Banach–Mazur play on $\mathbb{R}$ in which Bob plays
$(-1/(n + 1), 1/(n + 1))$ and Alice plays $(-1/(n + 2), 1/(n + 2))$. -/
noncomputable def shrinkingPlayReal : BanachMazurPlay ℝ where
  U n := ⟨Ioo (-1 / ((n : ℝ) + 1)) (1 / ((n : ℝ) + 1)), isOpen_Ioo⟩
  V n := ⟨Ioo (-1 / ((n : ℝ) + 2)) (1 / ((n : ℝ) + 2)), isOpen_Ioo⟩
  U_nonempty n := ⟨0, by
    have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    have hneg : -1 / ((n : ℝ) + 1) < 0 := div_neg_of_neg_of_pos (by norm_num) (by positivity)
    exact ⟨hneg, hpos⟩⟩
  V_nonempty n := ⟨0, by
    have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
    have hneg : -1 / ((n : ℝ) + 2) < 0 := div_neg_of_neg_of_pos (by norm_num) (by positivity)
    exact ⟨hneg, hpos⟩⟩
  V_le_U n x hx := by
    have hle : (1 : ℝ) / ((n : ℝ) + 2) ≤ 1 / ((n : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by linarith)
    have hneg_le : -1 / ((n : ℝ) + 1) ≤ -1 / ((n : ℝ) + 2) := by
      rw [neg_div, neg_div]
      exact neg_le_neg hle
    exact ⟨lt_of_le_of_lt hneg_le hx.1, lt_of_lt_of_le hx.2 hle⟩
  U_succ_le_V n x hx := by
    have heq : (((n + 1 : ℕ) : ℝ) + 1) = (n : ℝ) + 2 := by push_cast; ring
    simpa only [Opens.coe_mk, mem_Ioo, heq] using hx

/-- Bob wins `shrinkingPlayReal`, witnessed by $0 \in \bigcap_{n \in \mathbb{N}} V_n$. -/
theorem bobWins_shrinkingPlayReal : shrinkingPlayReal.BobWins := by
  rw [BanachMazurPlay.bobWins_iff]
  refine ⟨0, mem_iInter.mpr fun n ↦ ?_⟩
  change 0 ∈ Ioo (-1 / ((n : ℝ) + 2)) (1 / ((n : ℝ) + 2))
  have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
  have hneg : -1 / ((n : ℝ) + 2) < 0 := div_neg_of_neg_of_pos (by norm_num) (by positivity)
  exact ⟨hneg, hpos⟩

/-- Concrete Banach–Mazur play on $\mathbb{R}$ in which Bob plays $(n, \infty)$ and Alice plays
$(n + 1, \infty)$. -/
def shiftingPlayReal : BanachMazurPlay ℝ where
  U n := ⟨Ioi (n : ℝ), isOpen_Ioi⟩
  V n := ⟨Ioi ((n : ℝ) + 1), isOpen_Ioi⟩
  U_nonempty n := ⟨(n : ℝ) + 1, by change (n : ℝ) < (n : ℝ) + 1; linarith⟩
  V_nonempty n := ⟨(n : ℝ) + 2, by change (n : ℝ) + 1 < (n : ℝ) + 2; linarith⟩
  V_le_U n x hx := lt_trans (lt_add_one (n : ℝ)) hx
  U_succ_le_V n x hx := by
    simpa only [Opens.coe_mk, mem_Ioi, Nat.cast_add, Nat.cast_one] using hx

/-- Alice wins `shiftingPlayReal`, since $\bigcap_{n \in \mathbb{N}} (n + 1, \infty) = \emptyset$
by the Archimedean property of $\mathbb{R}$. -/
theorem aliceWins_shiftingPlayReal : shiftingPlayReal.AliceWins := by
  rw [BanachMazurPlay.aliceWins_iff, eq_empty_iff_forall_notMem]
  intro x hx
  obtain ⟨n, hn⟩ := exists_nat_ge x
  have hxn : (n : ℝ) + 1 < x := mem_iInter.mp hx n
  linarith

/-! ### Full-history versus opponent-only strategies and play bridges -/

/-- A full-history strategy for the first-moving player in the Banach–Mazur game on $X$: the
opening move $\sigma([])$ is a nonempty open set, and after any partial play
$[(U_0, V_0), \ldots, (U_{n-1}, V_{n-1})]$ ending in a nonempty open subset
$V_{n-1} \subseteq U_{n-1}$, the next move is a nonempty open subset contained in $V_{n-1}$. -/
@[ext]
structure FullHistoryFirstStrategy (X : Type*) [TopologicalSpace X] where
  /-- Open-set move chosen after a finite list of prior move pairs `(U_k, V_k)`. -/
  move : List (Opens X × Opens X) → Opens X
  /-- The opening move $U_0 = \sigma([])$ is nonempty. -/
  move_nil_nonempty : (move [] : Set X).Nonempty
  /-- Whenever $V \subseteq U$ is nonempty, $\sigma(h \mathbin{+\!\!+} [(U, V)])$ is nonempty. -/
  move_concat_nonempty : ∀ (h : List (Opens X × Opens X)) (U V : Opens X),
    (V : Set X).Nonempty → V ≤ U → (move (h ++ [(U, V)]) : Set X).Nonempty
  /-- Whenever $V \subseteq U$ is nonempty, $\sigma(h \mathbin{+\!\!+} [(U, V)]) \subseteq V$. -/
  move_concat_le : ∀ (h : List (Opens X × Opens X)) (U V : Opens X),
    (V : Set X).Nonempty → V ≤ U → move (h ++ [(U, V)]) ≤ V

namespace FullHistoryFirstStrategy

variable {X : Type*} [TopologicalSpace X]

/-- Reconstructs the full move-pair history $[(U_0, V_0), \ldots, (U_{n-1}, V_{n-1})]$ generated
by $\sigma$ against a finite list $[V_0, \ldots, V_{n-1}]$ of opponent moves. -/
def historyOfOpponent (σ : FullHistoryFirstStrategy X) (l : List (Opens X)) :
    List (Opens X × Opens X) :=
  choquetScanMoves (fun acc V ↦ (σ.move acc, V)) l

/-- Definitional expansion of `FullHistoryFirstStrategy.historyOfOpponent`. -/
lemma historyOfOpponent_def (σ : FullHistoryFirstStrategy X) (l : List (Opens X)) :
    σ.historyOfOpponent l = choquetScanMoves (fun acc V ↦ (σ.move acc, V)) l := by
  rfl

/-- On the empty opponent move list, `historyOfOpponent` is empty. -/
@[simp, grind =]
lemma historyOfOpponent_nil (σ : FullHistoryFirstStrategy X) :
    σ.historyOfOpponent [] = [] := by
  rfl

/-- Appending an opponent move $V$ appends the pair $(\sigma(h), V)$ to the reconstructed full
history $h = \sigma.\mathrm{historyOfOpponent}(l)$. -/
@[simp, grind =]
lemma historyOfOpponent_append_singleton (σ : FullHistoryFirstStrategy X) (l : List (Opens X))
    (V : Opens X) :
    σ.historyOfOpponent (l ++ [V]) =
      σ.historyOfOpponent l ++ [(σ.move (σ.historyOfOpponent l), V)] := by
  rw [historyOfOpponent_def, choquetScanMoves_append_singleton, ← historyOfOpponent_def]

private lemma map_snd_historyOfOpponent (σ : FullHistoryFirstStrategy X) (l : List (Opens X)) :
    (σ.historyOfOpponent l).map Prod.snd = l := by
  induction l using List.reverseRecOn with
  | nil => rfl
  | append_singleton l V ih => simp [ih]

/-- A `FullHistoryFirstStrategy` $\sigma$ is *winning* (for the player aiming for empty
intersection) if every legal opponent response sequence $V$ satisfies
$\bigcap_{n \in \mathbb{N}} V_n = \emptyset$. -/
def IsWinning (σ : FullHistoryFirstStrategy X) : Prop :=
  ∀ V : ℕ → Opens X,
    (∀ n, (V n : Set X).Nonempty ∧
      V n ≤ σ.move (σ.historyOfOpponent (List.ofFn (fun i : Fin n ↦ V i)))) →
    (⋂ n, (V n : Set X)) = ∅

/-- Definitional expansion of `FullHistoryFirstStrategy.IsWinning`. -/
lemma isWinning_def (σ : FullHistoryFirstStrategy X) :
    σ.IsWinning = ∀ V : ℕ → Opens X,
      (∀ n, (V n : Set X).Nonempty ∧
        V n ≤ σ.move (σ.historyOfOpponent (List.ofFn (fun i : Fin n ↦ V i)))) →
      (⋂ n, (V n : Set X)) = ∅ := by
  rfl

/-- Logical characterization of `FullHistoryFirstStrategy.IsWinning`. -/
@[simp, grind =]
lemma isWinning_iff {σ : FullHistoryFirstStrategy X} :
    σ.IsWinning ↔ ∀ V : ℕ → Opens X,
      (∀ n, (V n : Set X).Nonempty ∧
        V n ≤ σ.move (σ.historyOfOpponent (List.ofFn (fun i : Fin n ↦ V i)))) →
      (⋂ n, (V n : Set X)) = ∅ := by
  rfl

/-- Converts a full-history first-mover strategy into an opponent-move-only strategy by
reconstructing the first mover's own moves iteratively via `historyOfOpponent`. -/
def toOpponentOnly (σ : FullHistoryFirstStrategy X) : ChoquetPlayerOneStrategy X where
  move l := σ.move (σ.historyOfOpponent l)
  move_nil_nonempty := σ.move_nil_nonempty
  move_concat_nonempty h V hVne hVle := by
    rw [historyOfOpponent_append_singleton]
    exact σ.move_concat_nonempty (σ.historyOfOpponent h) (σ.move (σ.historyOfOpponent h)) V
      hVne hVle
  move_concat_le h V hVne hVle := by
    rw [historyOfOpponent_append_singleton]
    exact σ.move_concat_le (σ.historyOfOpponent h) (σ.move (σ.historyOfOpponent h)) V hVne hVle

/-- Evaluation of `FullHistoryFirstStrategy.toOpponentOnly` on an opponent move list. -/
@[simp, grind =]
lemma toOpponentOnly_move (σ : FullHistoryFirstStrategy X) (l : List (Opens X)) :
    σ.toOpponentOnly.move l = σ.move (σ.historyOfOpponent l) := by
  rfl

/-- Embeds an opponent-move-only first-mover strategy $\sigma_0$ as a `FullHistoryFirstStrategy`
that depends only on the opponent's moves along every legal play. -/
noncomputable def ofOpponentOnly (σ₀ : ChoquetPlayerOneStrategy X) :
    FullHistoryFirstStrategy X where
  move h := match h.reverse with
    | [] => σ₀.move []
    | (_, V) :: revInit =>
      have : Decidable (V ≤ σ₀.move (revInit.reverse.map Prod.snd)) := Classical.dec _
      if V ≤ σ₀.move (revInit.reverse.map Prod.snd) then
        σ₀.move (h.map Prod.snd)
      else
        V
  move_nil_nonempty := σ₀.move_nil_nonempty
  move_concat_nonempty h _ V hVne _ := by
    simp only [List.reverse_append, List.reverse_singleton, List.singleton_append,
      List.map_append, List.map_singleton]
    split_ifs with hle
    · rw [List.reverse_reverse] at hle
      exact σ₀.move_concat_nonempty (h.map Prod.snd) V hVne hle
    · exact hVne
  move_concat_le h _ V hVne _ := by
    simp only [List.reverse_append, List.reverse_singleton, List.singleton_append,
      List.map_append, List.map_singleton]
    split_ifs with hle
    · rw [List.reverse_reverse] at hle
      exact σ₀.move_concat_le (h.map Prod.snd) V hVne hle
    · exact le_rfl

private lemma move_ofOpponentOnly_eq (σ₀ : ChoquetPlayerOneStrategy X)
    (k : List (Opens X × Opens X)) :
    (ofOpponentOnly σ₀).move k =
      match k.reverse with
      | [] => σ₀.move []
      | (_, V) :: revInit =>
        have : Decidable (V ≤ σ₀.move (revInit.reverse.map Prod.snd)) := Classical.dec _
        if V ≤ σ₀.move (revInit.reverse.map Prod.snd) then
          σ₀.move (k.map Prod.snd)
        else
          V := by
  rfl

private lemma move_ofOpponentOnly_history_append (σ₀ : ChoquetPlayerOneStrategy X)
    (l : List (Opens X)) {V : Opens X} (hVle : V ≤ σ₀.move l) :
    (ofOpponentOnly σ₀).move ((ofOpponentOnly σ₀).historyOfOpponent (l ++ [V])) =
      σ₀.move (l ++ [V]) := by
  rw [historyOfOpponent_append_singleton, move_ofOpponentOnly_eq]
  have hmap : ((ofOpponentOnly σ₀).historyOfOpponent l).map Prod.snd = l :=
    map_snd_historyOfOpponent (ofOpponentOnly σ₀) l
  simp only [List.reverse_append, List.reverse_singleton, List.singleton_append,
    List.map_append, List.map_singleton]
  simp only [List.reverse_reverse, hmap, hVle, ↓reduceIte]

/-- Reducing a `FullHistoryFirstStrategy` to opponent moves preserves and reflects the winning
property. -/
theorem isWinning_toOpponentOnly_iff (σ : FullHistoryFirstStrategy X) :
    σ.toOpponentOnly.IsWinning ↔ σ.IsWinning := by
  rw [ChoquetPlayerOneStrategy.isWinning_iff, isWinning_iff]
  rfl

/-- Embedding an opponent-move-only strategy via `ofOpponentOnly` preserves and reflects the
winning property. -/
theorem isWinning_ofOpponentOnly_iff (σ₀ : ChoquetPlayerOneStrategy X) :
    (ofOpponentOnly σ₀).IsWinning ↔ σ₀.IsWinning := by
  rw [isWinning_iff, ChoquetPlayerOneStrategy.isWinning_iff]
  refine forall_congr' fun V ↦ imp_congr_left ?_
  have hstep : ∀ n,
      (∀ k ≤ n, V k ≤ (ofOpponentOnly σ₀).move
        ((ofOpponentOnly σ₀).historyOfOpponent (List.ofFn (fun i : Fin k ↦ V i)))) ↔
      (∀ k ≤ n, V k ≤ σ₀.move (List.ofFn (fun i : Fin k ↦ V i))) := by
    intro n
    induction n with
    | zero =>
      simp only [Nat.le_zero, forall_eq, List.ofFn_zero, historyOfOpponent_nil]
      rfl
    | succ n ih =>
      refine ⟨fun h k hk ↦ ?_, fun h k hk ↦ ?_⟩
      · rcases Nat.of_le_succ hk with hkn | rfl
        · exact (ih.mp fun j hj ↦ h j (Nat.le_succ_of_le hj)) k hkn
        · have hprev : V n ≤ σ₀.move (List.ofFn (fun i : Fin n ↦ V i)) :=
            (ih.mp fun j hj ↦ h j (Nat.le_succ_of_le hj)) n le_rfl
          have htop := h (n + 1) le_rfl
          simp only [List.ofFn_succ', List.concat_eq_append, Fin.val_last,
            Fin.val_castSucc] at htop ⊢
          rwa [move_ofOpponentOnly_history_append σ₀ _ hprev] at htop
      · rcases Nat.of_le_succ hk with hkn | rfl
        · exact (ih.mpr fun j hj ↦ h j (Nat.le_succ_of_le hj)) k hkn
        · have hprev : V n ≤ σ₀.move (List.ofFn (fun i : Fin n ↦ V i)) :=
            h n (Nat.le_succ n)
          have htop := h (n + 1) le_rfl
          simp only [List.ofFn_succ', List.concat_eq_append, Fin.val_last,
            Fin.val_castSucc] at htop ⊢
          rwa [move_ofOpponentOnly_history_append σ₀ _ hprev]
  exact ⟨fun h n ↦ ⟨(h n).1, (hstep n).mp (fun k _ ↦ (h k).2) n le_rfl⟩,
    fun h n ↦ ⟨(h n).1, (hstep n).mpr (fun k _ ↦ (h k).2) n le_rfl⟩⟩

end FullHistoryFirstStrategy

/-- A full-history first-mover winning strategy exists on $X$ if and only if an opponent-move-only
first-mover winning strategy exists on $X$. -/
theorem exists_winning_fullHistoryFirstStrategy_iff {X : Type*} [TopologicalSpace X] :
    (∃ σ : FullHistoryFirstStrategy X, σ.IsWinning) ↔
      ∃ σ₀ : ChoquetPlayerOneStrategy X, σ₀.IsWinning :=
  ⟨fun ⟨σ, hσ⟩ ↦ ⟨σ.toOpponentOnly, σ.isWinning_toOpponentOnly_iff.mpr hσ⟩,
   fun ⟨σ₀, hσ₀⟩ ↦
     ⟨FullHistoryFirstStrategy.ofOpponentOnly σ₀,
       (FullHistoryFirstStrategy.isWinning_ofOpponentOnly_iff σ₀).mpr hσ₀⟩⟩

/-- Assembles a `BanachMazurPlay` from a first-mover strategy $\sigma$ and a legal sequence $V$ of
opponent responses. -/
def firstMoverPlay {X : Type*} [TopologicalSpace X] (σ : ChoquetPlayerOneStrategy X)
    (V : ℕ → Opens X)
    (hV : ∀ n, (V n : Set X).Nonempty ∧ V n ≤ σ.move (List.ofFn (fun i : Fin n ↦ V i))) :
    BanachMazurPlay X where
  U n := σ.move (List.ofFn (fun i : Fin n ↦ V i))
  V := V
  U_nonempty n := by
    cases n with
    | zero => exact σ.move_nil_nonempty
    | succ k =>
      rw [List.ofFn_succ', List.concat_eq_append]
      exact σ.move_concat_nonempty _ (V k) (hV k).1 (hV k).2
  V_nonempty n := (hV n).1
  V_le_U n := (hV n).2
  U_succ_le_V n := by
    rw [List.ofFn_succ', List.concat_eq_append]
    exact σ.move_concat_le _ (V n) (hV n).1 (hV n).2

/-- Round-$n$ first-mover open set in `firstMoverPlay`. -/
@[simp, grind =]
lemma firstMoverPlay_U {X : Type*} [TopologicalSpace X] (σ : ChoquetPlayerOneStrategy X)
    (V : ℕ → Opens X)
    (hV : ∀ n, (V n : Set X).Nonempty ∧ V n ≤ σ.move (List.ofFn (fun i : Fin n ↦ V i))) (n : ℕ) :
    (firstMoverPlay σ V hV).U n = σ.move (List.ofFn (fun i : Fin n ↦ V i)) := by
  rfl

/-- Round-$n$ opponent open set in `firstMoverPlay`. -/
@[simp, grind =]
lemma firstMoverPlay_V {X : Type*} [TopologicalSpace X] (σ : ChoquetPlayerOneStrategy X)
    (V : ℕ → Opens X)
    (hV : ∀ n, (V n : Set X).Nonempty ∧ V n ≤ σ.move (List.ofFn (fun i : Fin n ↦ V i))) (n : ℕ) :
    (firstMoverPlay σ V hV).V n = V n := by
  rfl

/-- A first-mover strategy $\sigma$ is winning if and only if every generated `firstMoverPlay`
results in `BanachMazurPlay.AliceWins` (empty intersection). -/
theorem isWinning_firstMover_iff_aliceWins {X : Type*} [TopologicalSpace X]
    {σ : ChoquetPlayerOneStrategy X} :
    σ.IsWinning ↔
      ∀ (V : ℕ → Opens X)
        (hV : ∀ n, (V n : Set X).Nonempty ∧ V n ≤ σ.move (List.ofFn (fun i : Fin n ↦ V i))),
        (firstMoverPlay σ V hV).AliceWins := by
  rw [ChoquetPlayerOneStrategy.isWinning_iff]
  rfl

/-- Assembles a `BanachMazurPlay` from a second-mover strategy $\tau$ and a legal sequence $U$ of
first-mover open sets. -/
def secondMoverPlay {X : Type*} [TopologicalSpace X] (τ : ChoquetPlayerTwoStrategy X)
    (U : ℕ → Opens X) (hU0 : (U 0 : Set X).Nonempty)
    (hU : ∀ n, (U (n + 1) : Set X).Nonempty ∧
      U (n + 1) ≤ τ.move (List.ofFn (fun i : Fin (n + 1) ↦ U i))) :
    BanachMazurPlay X where
  U := U
  V n := τ.move (List.ofFn (fun i : Fin (n + 1) ↦ U i))
  U_nonempty n := Nat.casesOn n hU0 fun k ↦ (hU k).1
  V_nonempty n := by
    rw [List.ofFn_succ', List.concat_eq_append]
    exact τ.move_concat_nonempty _ (U n) (Nat.casesOn n hU0 fun k ↦ (hU k).1)
  V_le_U n := by
    rw [List.ofFn_succ', List.concat_eq_append]
    exact τ.move_concat_le _ (U n) (Nat.casesOn n hU0 fun k ↦ (hU k).1)
  U_succ_le_V n := (hU n).2

/-- Round-$n$ first-mover open set in `secondMoverPlay`. -/
@[simp, grind =]
lemma secondMoverPlay_U {X : Type*} [TopologicalSpace X] (τ : ChoquetPlayerTwoStrategy X)
    (U : ℕ → Opens X) (hU0 : (U 0 : Set X).Nonempty)
    (hU : ∀ n, (U (n + 1) : Set X).Nonempty ∧
      U (n + 1) ≤ τ.move (List.ofFn (fun i : Fin (n + 1) ↦ U i))) (n : ℕ) :
    (secondMoverPlay τ U hU0 hU).U n = U n := by
  rfl

/-- Round-$n$ second-mover open set in `secondMoverPlay`. -/
@[simp, grind =]
lemma secondMoverPlay_V {X : Type*} [TopologicalSpace X] (τ : ChoquetPlayerTwoStrategy X)
    (U : ℕ → Opens X) (hU0 : (U 0 : Set X).Nonempty)
    (hU : ∀ n, (U (n + 1) : Set X).Nonempty ∧
      U (n + 1) ≤ τ.move (List.ofFn (fun i : Fin (n + 1) ↦ U i))) (n : ℕ) :
    (secondMoverPlay τ U hU0 hU).V n = τ.move (List.ofFn (fun i : Fin (n + 1) ↦ U i)) := by
  rfl

/-- A second-mover strategy $\tau$ is winning for the empty target $\emptyset$ if and only if every
generated `secondMoverPlay` results in `BanachMazurPlay.AliceWins`. -/
theorem isWinningFor_empty_iff_secondMoverPlay_aliceWins {X : Type*} [TopologicalSpace X]
    {τ : ChoquetPlayerTwoStrategy X} :
    τ.IsWinningFor (∅ : Set X) ↔
      ∀ (U : ℕ → Opens X) (hU0 : (U 0 : Set X).Nonempty)
        (hU : ∀ n, (U (n + 1) : Set X).Nonempty ∧
          U (n + 1) ≤ τ.move (List.ofFn (fun i : Fin (n + 1) ↦ U i))),
        (secondMoverPlay τ U hU0 hU).AliceWins := by
  rw [ChoquetPlayerTwoStrategy.isWinningFor_iff]
  exact forall_congr' fun U ↦ imp_congr_right fun hU0 ↦ imp_congr_right fun hU ↦ subset_empty_iff

/-- A second-mover strategy $\tau$ is winning in the Choquet sense if and only if every generated
`secondMoverPlay` results in `BanachMazurPlay.BobWins`. -/
theorem isWinning_iff_secondMoverPlay_bobWins {X : Type*} [TopologicalSpace X]
    {τ : ChoquetPlayerTwoStrategy X} :
    τ.IsWinning ↔
      ∀ (U : ℕ → Opens X) (hU0 : (U 0 : Set X).Nonempty)
        (hU : ∀ n, (U (n + 1) : Set X).Nonempty ∧
          U (n + 1) ≤ τ.move (List.ofFn (fun i : Fin (n + 1) ↦ U i))),
        (secondMoverPlay τ U hU0 hU).BobWins := by
  rw [ChoquetPlayerTwoStrategy.isWinning_iff]
  rfl

/-! ### Meagre spaces give Alice a winning strategy, plus proof-step counterexamples -/

private lemma exists_nowhereDense_cover_of_isMeagre_univ {X : Type*} [TopologicalSpace X]
    (hX : IsMeagre (univ : Set X)) :
    ∃ E : ℕ → Set X, (∀ k, IsNowhereDense (E k)) ∧ (univ : Set X) ⊆ ⋃ k, E k := by
  obtain ⟨S, hSnd, hScnt, hSuniv⟩ := isMeagre_iff_countable_union_isNowhereDense.mp hX
  rcases S.eq_empty_or_nonempty with rfl | hSne
  · exact ⟨fun _ ↦ ∅, fun _ ↦ isNowhereDense_empty, by simpa using hSuniv⟩
  · obtain ⟨E, rfl⟩ := hScnt.exists_eq_range hSne
    exact ⟨E, fun k ↦ hSnd (E k) (mem_range_self k), by simpa [sUnion_range] using hSuniv⟩

/-- If a topological space $X$ is meagre in itself, then second-mover Alice has a winning strategy
for $\bigcap_{n \in \mathbb{N}} V_n = \emptyset$: decomposing $X = \bigcup_{k \in \mathbb{N}} E_k$
into nowhere-dense sets, Alice intersects Bob's round-$k$ move $U_k$ with the dense open complement
$(\overline{E_k})^c$. -/
theorem alice_hasWinningSecondMoverStrategy_of_isMeagre {X : Type*} [TopologicalSpace X]
    (hX : IsMeagre (univ : Set X)) : HasWinningBanachMazurStrategyII (∅ : Set X) := by
  obtain ⟨E, hEnd, hEcov⟩ := exists_nowhereDense_cover_of_isMeagre_univ hX
  have hdense : ∀ k, Dense ((closure (E k))ᶜ) :=
    fun k ↦ interior_eq_empty_iff_dense_compl.mp (hEnd k)
  let D : ℕ → Opens X := fun k ↦ ⟨(closure (E k))ᶜ, isClosed_closure.isOpen_compl⟩
  let τ : ChoquetPlayerTwoStrategy X :=
    { move := fun l ↦ match l.getLast? with
        | none => ⊥
        | some U => U ⊓ D (l.length - 1)
      move_concat_nonempty := fun h U hUne ↦ by
        simp only [List.getLast?_concat, List.length_append, List.length_singleton,
          Nat.add_sub_cancel, Opens.coe_inf]
        exact (hdense h.length).inter_open_nonempty U U.isOpen hUne
      move_concat_le := fun _ _ _ ↦ by simp }
  rw [hasWinningBanachMazurStrategyII_iff]
  refine ⟨τ, ChoquetPlayerTwoStrategy.isWinningFor_iff.mpr fun U _ _ x hx ↦ ?_⟩
  obtain ⟨k, hxk⟩ := mem_iUnion.mp (hEcov (mem_univ x))
  have hxV : x ∈ τ.move (List.ofFn (fun i : Fin (k + 1) ↦ U i)) := mem_iInter.mp hx k
  rw [List.ofFn_succ', List.concat_eq_append] at hxV
  have hxD : x ∈ D k := (by simpa [τ] using hxV : x ∈ U k ⊓ D k).2
  exact hxD (subset_closure hxk)

/-- Second-mover Alice has a winning strategy for $\bigcap_{n \in \mathbb{N}} V_n = \emptyset$ on
$X$ if and only if $X$ is meagre in itself. -/
theorem hasWinningSecondMoverStrategy_iff_isMeagre_univ {X : Type*} [TopologicalSpace X] :
    HasWinningBanachMazurStrategyII (∅ : Set X) ↔ IsMeagre (univ : Set X) := by
  refine ⟨fun h ↦ ?_, alice_hasWinningSecondMoverStrategy_of_isMeagre⟩
  have hres : (∅ : Set X) ∈ residual X := mem_residual_iff_hasWinningBanachMazurStrategyII.mpr h
  rwa [IsMeagre, compl_univ]

/-- If a nonempty topological space $X$ is meagre in itself, then first-mover Alice also has a
winning strategy in the Banach–Mazur game on $X$. -/
theorem alice_hasWinningFirstMoverStrategy_of_isMeagre {X : Type*} [TopologicalSpace X]
    [Nonempty X] (hX : IsMeagre (univ : Set X)) :
    ∃ σ : ChoquetPlayerOneStrategy X, σ.IsWinning := by
  obtain ⟨E, hEnd, hEcov⟩ := exists_nowhereDense_cover_of_isMeagre_univ hX
  have hdense : ∀ k, Dense ((closure (E k))ᶜ) :=
    fun k ↦ interior_eq_empty_iff_dense_compl.mp (hEnd k)
  let D : ℕ → Opens X := fun k ↦ ⟨(closure (E k))ᶜ, isClosed_closure.isOpen_compl⟩
  let σ : ChoquetPlayerOneStrategy X :=
    { move := fun l ↦ match l.getLast? with
        | none => ⊤
        | some V => V ⊓ D (l.length - 1)
      move_nil_nonempty := univ_nonempty
      move_concat_nonempty := fun h V hVne _ ↦ by
        simp only [List.getLast?_concat, List.length_append, List.length_singleton,
          Nat.add_sub_cancel, Opens.coe_inf]
        exact (hdense h.length).inter_open_nonempty V V.isOpen hVne
      move_concat_le := fun _ _ _ _ ↦ by simp }
  refine ⟨σ, ChoquetPlayerOneStrategy.isWinning_iff.mpr fun V hV ↦ ?_⟩
  refine eq_empty_iff_forall_notMem.mpr fun x hx ↦ ?_
  obtain ⟨k, hxk⟩ := mem_iUnion.mp (hEcov (mem_univ x))
  have hle := (hV (k + 1)).2
  rw [List.ofFn_succ', List.concat_eq_append] at hle
  have hxD : x ∈ D k := (by simpa [σ] using hle (mem_iInter.mp hx (k + 1)) : x ∈ V k ⊓ D k).2
  exact hxD (subset_closure hxk)

/-- The product metric space $\mathbb{Q} \times \mathbb{R}$ is meagre in itself yet uncountable,
showing that a meagre space need not be a countable union of nowhere-dense singletons. -/
theorem isMeagre_univ_and_not_countable_rat_prod_real :
    IsMeagre (univ : Set (ℚ × ℝ)) ∧ ¬ (univ : Set (ℚ × ℝ)).Countable := by
  constructor
  · have hnd : ∀ q : ℚ, IsNowhereDense (({q} : Set ℚ) ×ˢ (univ : Set ℝ)) := by
      intro q
      rw [(isClosed_singleton.prod isClosed_univ).isNowhereDense_iff, interior_prod_eq]
      have hint : interior ({q} : Set ℚ) = ∅ := by
        rw [eq_empty_iff_forall_notMem]
        intro x hx
        have hxq : x = q := mem_singleton_iff.mp (interior_subset hx)
        subst hxq
        obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hx)
        obtain ⟨y, hxy, hyr⟩ := exists_rat_btwn (show (x : ℝ) < (x : ℝ) + ε by linarith)
        have hy_mem : y ∈ Metric.ball x ε := by
          rw [Metric.mem_ball, Rat.dist_eq, abs_of_pos (sub_pos.mpr hxy)]
          linarith
        exact (ne_of_gt (Rat.cast_lt.mp hxy)) (mem_singleton_iff.mp (hball hy_mem))
      simp [hint]
    have hcov : (univ : Set (ℚ × ℝ)) = ⋃ q : ℚ, ({q} : Set ℚ) ×ˢ (univ : Set ℝ) := by
      ext ⟨q, r⟩
      simp
    rw [hcov]
    exact isMeagre_iUnion fun q ↦ (hnd q).isMeagre
  · intro hcnt
    have hinj : Function.Injective (fun r : ℝ ↦ ((0 : ℚ), r)) :=
      fun _ _ h ↦ (Prod.mk.inj h).2
    have hpre : ((fun r : ℝ ↦ ((0 : ℚ), r)) ⁻¹' range (fun r : ℝ ↦ ((0 : ℚ), r))) = univ := by
      ext r
      simp
    have huniv_cnt : (univ : Set ℝ).Countable :=
      hpre ▸ (hcnt.mono (subset_univ (range fun r : ℝ ↦ ((0 : ℚ), r)))).preimage hinj
    exact Cardinal.not_countable_real huniv_cnt

/-- The harmonic sequence image $\{1 / (n + 1) \mid n \in \mathbb{N}\} \subseteq \mathbb{R}$. -/
noncomputable def invSuccSet : Set ℝ :=
  range fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)

/-- Definitional expansion of `invSuccSet`. -/
lemma invSuccSet_def :
    invSuccSet = range (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) := by
  rfl

/-- Membership characterization of `invSuccSet`. -/
@[simp, grind =]
lemma mem_invSuccSet_iff {x : ℝ} :
    x ∈ invSuccSet ↔ ∃ n : ℕ, (1 : ℝ) / ((n : ℝ) + 1) = x := by
  rfl

/-- `invSuccSet` is nowhere dense in $\mathbb{R}$, yet $(-1, 1) \setminus \mathrm{invSuccSet}$ is
not open because $0 \in (-1, 1) \setminus \mathrm{invSuccSet}$ is an accumulation point of
`invSuccSet`. -/
theorem isNowhereDense_range_inv_succ_and_not_isOpen_sdiff :
    IsNowhereDense invSuccSet ∧ ¬ IsOpen (Ioo (-1 : ℝ) 1 \ invSuccSet) := by
  constructor
  · have htend : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    have hclosed : IsClosed (insert (0 : ℝ) invSuccSet) :=
      (htend.isCompact_insert_range).isClosed
    have hcl_sub : closure invSuccSet ⊆ insert (0 : ℝ) invSuccSet :=
      hclosed.closure_subset_iff.mpr (subset_insert (0 : ℝ) invSuccSet)
    have hnd_pt : ∀ y : ℝ, IsNowhereDense ({y} : Set ℝ) := fun y ↦
      isClosed_singleton.isNowhereDense_iff.mpr (by simp)
    have hm : IsMeagre (insert (0 : ℝ) invSuccSet) := by
      rw [insert_eq]
      refine (hnd_pt 0).isMeagre.union ?_
      rw [invSuccSet_def, ← iUnion_singleton_eq_range]
      exact isMeagre_iUnion fun n ↦ (hnd_pt _).isMeagre
    have hint_empty : interior (insert (0 : ℝ) invSuccSet) = ∅ :=
      baireSpace_iff_forall_isMeagre_interior_eq_empty.mp inferInstance _ hm
    exact eq_empty_of_subset (interior_mono hcl_sub) hint_empty
  · intro ho
    have h0_notMem : (0 : ℝ) ∉ invSuccSet := by
      rintro ⟨n, hn⟩
      have hpos : (0 : ℝ) < (1 : ℝ) / ((n : ℝ) + 1) := by positivity
      linarith
    have h0_mem : (0 : ℝ) ∈ Ioo (-1 : ℝ) 1 \ invSuccSet := ⟨by norm_num, h0_notMem⟩
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp ho 0 h0_mem
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
    let x : ℝ := (1 : ℝ) / ((n : ℝ) + 1)
    have hx_pos : 0 < x := by positivity
    have hx_ball : x ∈ Metric.ball (0 : ℝ) ε := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hx_pos]
      exact hn
    exact (hball hx_ball).2 ⟨n, rfl⟩

/-! ### Disjoint dense subcollections of shrinking open-set maps -/

/-- The family $\tau(O)$ of all nonempty open subsets of $X$ contained in $O$. -/
def nonemptyOpenSubsets {X : Type*} [TopologicalSpace X] (O : Set X) : Set (Set X) :=
  {V : Set X | IsOpen V ∧ V.Nonempty ∧ V ⊆ O}

/-- Definitional expansion of `nonemptyOpenSubsets`. -/
lemma nonemptyOpenSubsets_def {X : Type*} [TopologicalSpace X] (O : Set X) :
    nonemptyOpenSubsets O = {V : Set X | IsOpen V ∧ V.Nonempty ∧ V ⊆ O} := by
  rfl

/-- Membership characterization of `nonemptyOpenSubsets`. -/
@[simp, grind =]
lemma mem_nonemptyOpenSubsets_iff {X : Type*} [TopologicalSpace X] {O V : Set X} :
    V ∈ nonemptyOpenSubsets O ↔ IsOpen V ∧ V.Nonempty ∧ V ⊆ O := by
  rfl

/-- For any open set $O \subseteq X$ and any shrinking map $f : \tau(O) \to \tau(O)$ satisfying
$f(V) \subseteq V$ for every $V \in \tau(O)$, Zorn's lemma produces a pairwise disjoint
subcollection $\mathcal{U} \subseteq f(\tau(O))$ whose union is dense in $O$. -/
theorem exists_pairwiseDisjoint_subset_range_dense {X : Type*} [TopologicalSpace X] {O : Set X}
    (hOo : IsOpen O) (f : nonemptyOpenSubsets O → nonemptyOpenSubsets O)
    (hf : ∀ V : nonemptyOpenSubsets O, (f V : Set X) ⊆ (V : Set X)) :
    ∃ 𝒰 : Set (Set X),
      𝒰 ⊆ Subtype.val '' range f ∧
      𝒰.PairwiseDisjoint id ∧
      Dense ((↑) ⁻¹' (⋃₀ 𝒰) : Set O) ∧
      O ⊆ closure (⋃₀ 𝒰) := by
  let adm : Set (Set X) → Prop :=
    fun 𝒮 ↦ 𝒮 ⊆ Subtype.val '' range f ∧ 𝒮.PairwiseDisjoint id
  obtain ⟨𝒰, h𝒰⟩ := zorn_subset {𝒮 | adm 𝒮} fun c hc hchain ↦ by
    refine ⟨⋃₀ c, ⟨?_, ?_⟩, fun s hs ↦ subset_sUnion_of_mem hs⟩
    · rintro W ⟨s, hsc, hWs⟩
      exact (hc hsc).1 hWs
    · rintro W₁ ⟨s₁, hs₁c, hW₁⟩ W₂ ⟨s₂, hs₂c, hW₂⟩ hne
      rcases hchain.total hs₁c hs₂c with hle | hle
      · exact (hc hs₂c).2 (hle hW₁) hW₂ hne
      · exact (hc hs₁c).2 hW₁ (hle hW₂) hne
  have h𝒰_sub : 𝒰 ⊆ Subtype.val '' range f := h𝒰.prop.1
  have h𝒰_pd : 𝒰.PairwiseDisjoint id := h𝒰.prop.2
  have hsUnion_sub_O : ⋃₀ 𝒰 ⊆ O := by
    rintro x ⟨M, hM𝒰, hxM⟩
    obtain ⟨_, ⟨V, rfl⟩, rfl⟩ := h𝒰_sub hM𝒰
    exact (f V).2.2.2 hxM
  have hinter : ∀ W : Set X, IsOpen W → (W ∩ O).Nonempty → (W ∩ ⋃₀ 𝒰).Nonempty := by
    intro W hWo hWOne
    by_contra hempty
    rw [not_nonempty_iff_eq_empty] at hempty
    let V : nonemptyOpenSubsets O := ⟨W ∩ O, hWo.inter hOo, hWOne, inter_subset_right⟩
    let M₀ : Set X := (f V : Set X)
    have hM₀_ne : M₀.Nonempty := (f V).2.2.1
    have hM₀_sub_W : M₀ ⊆ W := (hf V).trans inter_subset_left
    have hM₀_range : M₀ ∈ Subtype.val '' range f := ⟨f V, ⟨V, rfl⟩, rfl⟩
    have hdisj_all : ∀ M ∈ 𝒰, Disjoint M₀ M := fun M hM𝒰 ↦
      disjoint_iff_inter_eq_empty.mpr <|
        eq_empty_of_subset (inter_subset_inter hM₀_sub_W (subset_sUnion_of_mem hM𝒰)) hempty
    have hM₀_notMem : M₀ ∉ 𝒰 := fun hM₀𝒰 ↦
      let ⟨z, hz⟩ := hM₀_ne
      disjoint_left.mp (hdisj_all M₀ hM₀𝒰) hz hz
    have hins : adm (insert M₀ 𝒰) :=
      ⟨insert_subset_iff.mpr ⟨hM₀_range, h𝒰_sub⟩,
        pairwiseDisjoint_insert.mpr ⟨h𝒰_pd, fun M hM𝒰 _ ↦ hdisj_all M hM𝒰⟩⟩
    exact hM₀_notMem (h𝒰.eq_of_subset hins (subset_insert M₀ 𝒰) ▸ mem_insert M₀ 𝒰)
  have hcl : O ⊆ closure (⋃₀ 𝒰) := fun x hxO ↦
    mem_closure_iff.mpr fun W hWo hxW ↦ hinter W hWo ⟨x, hxW, hxO⟩
  have hdense : Dense ((↑) ⁻¹' (⋃₀ 𝒰) : Set O) := by
    refine dense_iff_inter_open.mpr fun G hGo ⟨⟨x, hxO⟩, hxG⟩ ↦ ?_
    obtain ⟨W, hWo, rfl⟩ := isOpen_induced_iff.mp hGo
    obtain ⟨y, hyW, hyU⟩ := hinter W hWo ⟨x, hxG, hxO⟩
    exact ⟨⟨y, hsUnion_sub_O hyU⟩, hyW, hyU⟩
  exact ⟨𝒰, h𝒰_sub, h𝒰_pd, hdense, hcl⟩

/-- Nonempty variant of `exists_pairwiseDisjoint_subset_range_dense`: when $O$ is nonempty and
open, any pairwise disjoint subcollection $\mathcal{U} \subseteq f(\tau(O))$ with dense union in $O$
is automatically nonempty. -/
theorem exists_pairwiseDisjoint_subset_range_dense_of_nonempty {X : Type*} [TopologicalSpace X]
    {O : Set X} (hOo : IsOpen O) (hOne : O.Nonempty)
    (f : nonemptyOpenSubsets O → nonemptyOpenSubsets O)
    (hf : ∀ V : nonemptyOpenSubsets O, (f V : Set X) ⊆ (V : Set X)) :
    ∃ 𝒰 : Set (Set X),
      𝒰.Nonempty ∧
      𝒰 ⊆ Subtype.val '' range f ∧
      𝒰.PairwiseDisjoint id ∧
      Dense ((↑) ⁻¹' (⋃₀ 𝒰) : Set O) ∧
      O ⊆ closure (⋃₀ 𝒰) := by
  obtain ⟨𝒰, hsub, hpd, hdense, hcl⟩ := exists_pairwiseDisjoint_subset_range_dense hOo f hf
  obtain ⟨x, hxO⟩ := hOne
  obtain ⟨_, _, M, hM𝒰, _⟩ := mem_closure_iff.mp (hcl hxO) O hOo hxO
  exact ⟨𝒰, ⟨M, hM𝒰⟩, hsub, hpd, hdense, hcl⟩

/-! ### Baire spaces admit no winning strategy for Alice, plus turn-order separation -/

private lemma isNowhereDense_sdiff_of_isOpen_of_subset_closure {X : Type*} [TopologicalSpace X]
    {U G : Set X} (hGo : IsOpen G) (hsub : U ⊆ closure G) :
    IsNowhereDense (U \ G) := by
  refine IsNowhereDense.mono (sdiff_subset_sdiff_left hsub) ?_
  rw [← hGo.frontier_eq, isClosed_frontier.isNowhereDense_iff, ← frontier_compl]
  exact interior_frontier hGo.isClosed_compl

/-- In a Baire space $X$, first-mover Alice has no winning strategy in the Banach–Mazur game on
$X$: iteratively applying `exists_pairwiseDisjoint_subset_range_dense` builds levels
$\mathcal{U}_n$ of pairwise disjoint strategy moves whose unions $O_n = \bigcup \mathcal{U}_n$ are
dense open in $U_0 = \sigma([])$, and since $U_0$ is non-meagre in $X$, any point in
$\bigcap_{n \in \mathbb{N}} O_n$ traces a unique winning play for Bob. -/
theorem not_exists_winning_firstMoverStrategy_of_baireSpace {X : Type*} [TopologicalSpace X]
    [BaireSpace X] : ¬ ∃ σ : ChoquetPlayerOneStrategy X, σ.IsWinning := by
  rintro ⟨σ, hwin⟩
  let stepFn : ∀ h : List (Opens X),
      nonemptyOpenSubsets (σ.move h : Set X) → nonemptyOpenSubsets (σ.move h : Set X) :=
    fun h V ↦
      let Vo : Opens X := ⟨V.1, V.2.1⟩
      ⟨(σ.move (h ++ [Vo]) : Set X), (σ.move (h ++ [Vo])).isOpen,
        σ.move_concat_nonempty h Vo V.2.2.1 V.2.2.2,
        (σ.move_concat_le h Vo V.2.2.1 V.2.2.2).trans V.2.2.2⟩
  have hstep_sub : ∀ (h : List (Opens X)) (V : nonemptyOpenSubsets (σ.move h : Set X)),
      (stepFn h V : Set X) ⊆ (V : Set X) :=
    fun h V ↦ σ.move_concat_le h ⟨V.1, V.2.1⟩ V.2.2.1 V.2.2.2
  have hex_level : ∀ h : List (Opens X), ∃ 𝒰 : Set (Set X),
      𝒰 ⊆ Subtype.val '' range (stepFn h) ∧
      𝒰.PairwiseDisjoint id ∧
      (σ.move h : Set X) ⊆ closure (⋃₀ 𝒰) := fun h ↦ by
    obtain ⟨𝒰, hsub, hpd, _, hcl⟩ :=
      exists_pairwiseDisjoint_subset_range_dense (σ.move h).isOpen (stepFn h) (hstep_sub h)
    exact ⟨𝒰, hsub, hpd, hcl⟩
  choose 𝒰 h𝒰_sub h𝒰_pd h𝒰_cl using hex_level
  have hex_wit : ∀ (h : List (Opens X)) (M : Set X), M ∈ 𝒰 h →
      ∃ Vo : Opens X, (Vo : Set X).Nonempty ∧ Vo ≤ σ.move h ∧
        (σ.move (h ++ [Vo]) : Set X) = M := fun h M hM ↦ by
    obtain ⟨_, ⟨V, rfl⟩, rfl⟩ := h𝒰_sub h hM
    exact ⟨⟨V.1, V.2.1⟩, V.2.2.1, V.2.2.2, rfl⟩
  choose! Vwit hVwit_ne hVwit_le hVwit_eq using hex_wit
  let U₀ : Opens X := σ.move []
  let T : ℕ → Set (List (Opens X)) := fun n ↦
    Nat.rec {[]} (fun _ Tn ↦ {h' | ∃ h ∈ Tn, ∃ M ∈ 𝒰 h, h' = h ++ [Vwit h M]}) n
  have hT_props : ∀ n,
      (∀ h ∈ T n, σ.move h ≤ U₀) ∧
      (T n).PairwiseDisjoint (fun h ↦ (σ.move h : Set X)) ∧
      (U₀ : Set X) ⊆ closure (⋃ h ∈ T n, (σ.move h : Set X)) := by
    intro n
    induction n with
    | zero =>
      refine ⟨fun _ hh ↦ hh ▸ le_rfl, pairwiseDisjoint_singleton [] _, ?_⟩
      simpa [T, U₀] using subset_closure (s := (U₀ : Set X))
    | succ n ih =>
      obtain ⟨hleU₀, hpd, hcl⟩ := ih
      refine ⟨?_, ?_, ?_⟩
      · rintro _ ⟨h, hh, M, hM, rfl⟩
        exact (σ.move_concat_le h (Vwit h M) (hVwit_ne h M hM) (hVwit_le h M hM)).trans
          ((hVwit_le h M hM).trans (hleU₀ h hh))
      · rintro _ ⟨h₁, hh₁, M₁, hM₁, rfl⟩ _ ⟨h₂, hh₂, M₂, hM₂, rfl⟩ hne
        by_cases hh : h₁ = h₂
        · subst hh
          have hMne : M₁ ≠ M₂ := fun hMeq ↦ hne (by rw [hMeq])
          dsimp only [Function.onFun]
          rw [hVwit_eq h₁ M₁ hM₁, hVwit_eq h₁ M₂ hM₂]
          exact h𝒰_pd h₁ hM₁ hM₂ hMne
        · have hsub₁ : σ.move (h₁ ++ [Vwit h₁ M₁]) ≤ σ.move h₁ :=
            (σ.move_concat_le h₁ (Vwit h₁ M₁) (hVwit_ne h₁ M₁ hM₁) (hVwit_le h₁ M₁ hM₁)).trans
              (hVwit_le h₁ M₁ hM₁)
          have hsub₂ : σ.move (h₂ ++ [Vwit h₂ M₂]) ≤ σ.move h₂ :=
            (σ.move_concat_le h₂ (Vwit h₂ M₂) (hVwit_ne h₂ M₂ hM₂) (hVwit_le h₂ M₂ hM₂)).trans
              (hVwit_le h₂ M₂ hM₂)
          exact (hpd hh₁ hh₂ hh).mono hsub₁ hsub₂
      · refine hcl.trans (isClosed_closure.closure_subset_iff.mpr ?_)
        refine iUnion₂_subset fun h hh ↦ (h𝒰_cl h).trans (closure_mono ?_)
        rintro x ⟨M, hM, hxM⟩
        refine mem_iUnion₂.mpr ⟨h ++ [Vwit h M], ⟨h, hh, M, hM, rfl⟩, ?_⟩
        rwa [hVwit_eq h M hM]
  let Oseq : ℕ → Set X := fun n ↦ ⋃ h ∈ T (n + 1), (σ.move h : Set X)
  have hOseq_open : ∀ n, IsOpen (Oseq n) :=
    fun n ↦ isOpen_biUnion fun h _ ↦ (σ.move h).isOpen
  have hOseq_sub : ∀ n, Oseq n ⊆ (U₀ : Set X) :=
    fun n ↦ iUnion₂_subset fun h hh ↦ (hT_props (n + 1)).1 h hh
  have hOseq_nonempty : (⋂ n, Oseq n).Nonempty := by
    by_contra hempty
    rw [not_nonempty_iff_eq_empty] at hempty
    have hcov : (U₀ : Set X) ⊆ ⋃ n, ((U₀ : Set X) \ Oseq n) := fun x hxU₀ ↦ by
      have hx_not : x ∉ ⋂ n, Oseq n := hempty ▸ notMem_empty x
      rw [mem_iInter, not_forall] at hx_not
      obtain ⟨n, hxn⟩ := hx_not
      exact mem_iUnion.mpr ⟨n, hxU₀, hxn⟩
    have hmU₀ : IsMeagre (U₀ : Set X) :=
      (isMeagre_iUnion fun n ↦
        (isNowhereDense_sdiff_of_isOpen_of_subset_closure (hOseq_open n)
          (hT_props (n + 1)).2.2).isMeagre).mono hcov
    exact (baireSpace_iff_forall_isOpen_nonempty_not_isMeagre (X := X)).mp inferInstance
      (U₀ : Set X) U₀.isOpen σ.move_nil_nonempty hmU₀
  obtain ⟨x, hxO⟩ := hOseq_nonempty
  have hxU₀ : x ∈ U₀ := hOseq_sub 0 (mem_iInter.mp hxO 0)
  have hxT : ∀ n, ∃ h, h ∈ T n ∧ x ∈ σ.move h := fun n ↦ by
    cases n with
    | zero => exact ⟨[], rfl, hxU₀⟩
    | succ k =>
      obtain ⟨h, hh, hxh⟩ := mem_iUnion₂.mp (mem_iInter.mp hxO k)
      exact ⟨h, hh, hxh⟩
  choose hSeq hhSeq using hxT
  have hhSeq_uniq : ∀ n {h : List (Opens X)}, h ∈ T n → x ∈ σ.move h → h = hSeq n :=
    fun n h hh hxh ↦ by_contra fun hne ↦
      disjoint_left.mp ((hT_props n).2.1 hh (hhSeq n).1 hne) hxh (hhSeq n).2
  let V : ℕ → Opens X := fun n ↦ (hSeq (n + 1)).getLastD ⊥
  have hStep : ∀ n, hSeq (n + 1) = hSeq n ++ [V n] ∧
      (V n : Set X).Nonempty ∧ V n ≤ σ.move (hSeq n) := by
    intro n
    obtain ⟨h', hh', M, hM, hEq⟩ := (hhSeq (n + 1)).1
    have hxh' : x ∈ σ.move h' :=
      (hVwit_le h' M hM)
        (σ.move_concat_le h' (Vwit h' M) (hVwit_ne h' M hM) (hVwit_le h' M hM)
          (hEq ▸ (hhSeq (n + 1)).2))
    have hh'_eq : h' = hSeq n := hhSeq_uniq n hh' hxh'
    subst hh'_eq
    have hVw : V n = Vwit (hSeq n) M := by simp [V, hEq]
    exact ⟨hVw ▸ hEq, hVw ▸ hVwit_ne (hSeq n) M hM, hVw ▸ hVwit_le (hSeq n) M hM⟩
  have hhSeq_ofFn : ∀ n, hSeq n = List.ofFn (fun i : Fin n ↦ V i) := by
    intro n
    induction n with
    | zero => simpa [T] using (hhSeq 0).1
    | succ n ih => rw [(hStep n).1, ih, List.ofFn_succ', List.concat_eq_append]; rfl
  have hV_legal : ∀ n, (V n : Set X).Nonempty ∧
      V n ≤ σ.move (List.ofFn (fun i : Fin n ↦ V i)) := fun n ↦ by
    rw [← hhSeq_ofFn n]
    exact ⟨(hStep n).2.1, (hStep n).2.2⟩
  have hxV : x ∈ ⋂ n, (V n : Set X) := mem_iInter.mpr fun n ↦
    σ.move_concat_le (hSeq n) (V n) (hStep n).2.1 (hStep n).2.2
      ((hStep n).1 ▸ (hhSeq (n + 1)).2)
  exact (Nonempty.ne_empty ⟨x, hxV⟩) (ChoquetPlayerOneStrategy.isWinning_iff.mp hwin V hV_legal)

/-- A topological space $X$ is a Baire space if and only if first-mover Alice has no winning
strategy in the Banach–Mazur game on $X$. -/
theorem baireSpace_iff_not_exists_winning_firstMoverStrategy {X : Type*} [TopologicalSpace X] :
    BaireSpace X ↔ ¬ ∃ σ : ChoquetPlayerOneStrategy X, σ.IsWinning :=
  ⟨fun _ ↦ not_exists_winning_firstMoverStrategy_of_baireSpace,
   baireSpace_iff_not_exists_winning_choquetPlayerOneStrategy.mpr⟩

/-- On any nonempty Baire space $X$, second-mover Alice has no winning strategy for
$\bigcap_{n \in \mathbb{N}} V_n = \emptyset$. -/
theorem not_hasWinningSecondMoverStrategy_of_baireSpace {X : Type*} [TopologicalSpace X]
    [Nonempty X] [BaireSpace X] : ¬ HasWinningBanachMazurStrategyII (∅ : Set X) := by
  intro h
  have hm : IsMeagre (univ : Set X) := hasWinningSecondMoverStrategy_iff_isMeagre_univ.mp h
  exact baireSpace_iff_forall_isOpen_nonempty_not_isMeagre.mp inferInstance
    univ isOpen_univ univ_nonempty hm

/-- Subset $(-\infty, 0] \cup ((1, \infty) \cap \mathbb{Q})$ of $\mathbb{R}$ combining a Baire open
half-line with a nonempty countable rational ray. -/
def MixedCategorySet : Set ℝ :=
  Iic 0 ∪ (Ioi 1 ∩ range ((↑) : ℚ → ℝ))

/-- Definitional expansion of `MixedCategorySet`. -/
lemma mixedCategorySet_def :
    MixedCategorySet = Iic 0 ∪ (Ioi 1 ∩ range ((↑) : ℚ → ℝ)) := by
  rfl

/-- Membership characterization of `MixedCategorySet`. -/
@[simp, grind =]
lemma mem_mixedCategorySet_iff {x : ℝ} :
    x ∈ MixedCategorySet ↔ x ≤ 0 ∨ (1 < x ∧ x ∈ range ((↑) : ℚ → ℝ)) := by
  rfl

/-- Metric subspace $(-\infty, 0] \cup ((1, \infty) \cap \mathbb{Q}) \subseteq \mathbb{R}$
separating first-mover and second-mover solvability for Alice in the Banach–Mazur game. -/
abbrev MixedCategoryReal : Type :=
  ↥MixedCategorySet

/-- `MixedCategoryReal` is nonempty, witnessed by $0 \in (-\infty, 0]$. -/
instance instNonemptyMixedCategoryReal : Nonempty MixedCategoryReal :=
  ⟨⟨0, Or.inl le_rfl⟩⟩

/-- First-mover Alice has a winning strategy on `MixedCategoryReal` by opening with the rational
ray $\{x \in \mathrm{MixedCategoryReal} \mid 1 < x\}$ and avoiding the $n$-th rational at step
$n$. -/
theorem exists_winning_firstMoverStrategy_mixedCategoryReal :
    ∃ σ : ChoquetPlayerOneStrategy MixedCategoryReal, σ.IsWinning := by
  obtain ⟨e, he⟩ := exists_surjective_nat ℚ
  let U₀ : Opens MixedCategoryReal :=
    ⟨{x : MixedCategoryReal | (1 : ℝ) < x.1}, isOpen_lt continuous_const continuous_subtype_val⟩
  let D : ℚ → Opens MixedCategoryReal := fun q ↦
    ⟨{x : MixedCategoryReal | x.1 ≠ (q : ℝ)}, isOpen_ne_fun continuous_subtype_val continuous_const⟩
  have hU₀_ne : (U₀ : Set MixedCategoryReal).Nonempty :=
    ⟨⟨2, Or.inr ⟨by norm_num, 2, by norm_num⟩⟩, by change (1 : ℝ) < 2; norm_num⟩
  have hstep_ne : ∀ (V : Opens MixedCategoryReal) (q : ℚ),
      (V : Set MixedCategoryReal).Nonempty → V ≤ U₀ →
      ((V ⊓ D q : Opens MixedCategoryReal) : Set MixedCategoryReal).Nonempty := by
    intro V q ⟨y, hyV⟩ hVU₀
    have hy1 : (1 : ℝ) < y.1 := hVU₀ hyV
    by_cases hyq : y.1 = (q : ℝ)
    · obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp V.isOpen y hyV
      obtain ⟨q', hq'lo, hq'hi⟩ := exists_rat_btwn (show y.1 < y.1 + ε by linarith)
      let z : MixedCategoryReal := ⟨(q' : ℝ), Or.inr ⟨lt_trans hy1 hq'lo, q', rfl⟩⟩
      have hz_ball : z ∈ Metric.ball y ε := by
        rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq, abs_of_pos (sub_pos.mpr hq'lo)]
        linarith
      exact ⟨z, hball hz_ball, ne_of_gt (hyq ▸ hq'lo)⟩
    · exact ⟨y, hyV, hyq⟩
  let σ : ChoquetPlayerOneStrategy MixedCategoryReal :=
    { move := fun l ↦ match l.getLast? with
        | none => U₀
        | some V => V ⊓ U₀ ⊓ D (e (l.length - 1))
      move_nil_nonempty := hU₀_ne
      move_concat_nonempty := fun h V hVne hVle ↦ by
        have hmove_le : (match h.getLast? with
            | none => U₀
            | some W => W ⊓ U₀ ⊓ D (e (h.length - 1))) ≤ U₀ := by
          cases h.getLast? with
          | none => exact le_rfl
          | some W => exact inf_le_left.trans inf_le_right
        have hVU₀ : V ≤ U₀ := hVle.trans hmove_le
        simp only [List.getLast?_concat, List.length_append, List.length_singleton,
          Nat.add_sub_cancel, inf_of_le_left hVU₀]
        exact hstep_ne V (e h.length) hVne hVU₀
      move_concat_le := fun _ _ _ _ ↦ by
        simp only [List.getLast?_concat]
        exact inf_le_left.trans inf_le_left }
  refine ⟨σ, ChoquetPlayerOneStrategy.isWinning_iff.mpr fun V hV ↦ ?_⟩
  refine eq_empty_iff_forall_notMem.mpr fun x hx ↦ ?_
  have hx0 : x ∈ V 0 := mem_iInter.mp hx 0
  have hx1 : (1 : ℝ) < x.1 := (hV 0).2 hx0
  have hx_rat : x.1 ∈ range ((↑) : ℚ → ℝ) := by
    rcases x.2 with hxle | ⟨_, hxrat⟩
    · rw [mem_Iic] at hxle
      linarith
    · exact hxrat
  obtain ⟨q, hxq⟩ := hx_rat
  obtain ⟨k, rfl⟩ := he q
  have hle := (hV (k + 1)).2
  rw [List.ofFn_succ', List.concat_eq_append] at hle
  have hxD : x ∈ D (e k) :=
    (by simpa [σ] using hle (mem_iInter.mp hx (k + 1)) : x ∈ V k ⊓ U₀ ⊓ D (e k)).2
  exact hxD hxq.symm

/-- `MixedCategoryReal` is not a Baire space, since first-mover Alice possesses a winning strategy
on it. -/
theorem not_baireSpace_mixedCategoryReal : ¬ BaireSpace MixedCategoryReal :=
  fun hB ↦ @not_exists_winning_firstMoverStrategy_of_baireSpace MixedCategoryReal _ hB
    exists_winning_firstMoverStrategy_mixedCategoryReal

/-- `MixedCategoryReal` is not meagre in itself, because its nonempty open negative ray
$\{x \mid x < 0\}$ is homeomorphic to the Baire open half-line
$(-\infty, 0) \subseteq \mathbb{R}$. -/
theorem not_isMeagre_univ_mixedCategoryReal : ¬ IsMeagre (univ : Set MixedCategoryReal) := by
  intro hm
  let W : Set MixedCategoryReal := {x : MixedCategoryReal | x.1 < 0}
  have hWo : IsOpen W := isOpen_lt continuous_subtype_val continuous_const
  let e : ↥W ≃ₜ ↥(Iio (0 : ℝ)) :=
    { toFun := fun y ↦ ⟨y.1.1, y.2⟩
      invFun := fun z ↦ ⟨⟨z.1, Or.inl (le_of_lt z.2)⟩, z.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      continuous_toFun :=
        Continuous.subtype_mk (continuous_subtype_val.comp continuous_subtype_val) _
      continuous_invFun :=
        Continuous.subtype_mk (Continuous.subtype_mk continuous_subtype_val _) _ }
  have hChoqIio : IsChoquetSpace ↥(Iio (0 : ℝ)) := isOpen_Iio.isChoquetSpace
  have hChoqW : IsChoquetSpace ↥W := e.symm.isChoquetSpace
  obtain ⟨E, hEnd, hEcov⟩ := exists_nowhereDense_cover_of_isMeagre_univ hm
  have hEndW : ∀ k, IsNowhereDense ((↑) ⁻¹' E k : Set ↥W) := by
    intro k
    rw [IsNowhereDense, eq_empty_iff_forall_notMem]
    intro y hy
    let G : Set ↥W := interior (closure ((↑) ⁻¹' E k : Set ↥W))
    have hGo_amb : IsOpen (Subtype.val '' G) := hWo.isOpenMap_subtype_val G isOpen_interior
    have hG_sub : Subtype.val '' G ⊆ closure (E k) := by
      rintro _ ⟨z, hzG, rfl⟩
      refine mem_closure_iff.mpr fun U hUo hzU ↦ ?_
      have hUpre_open : IsOpen (Subtype.val ⁻¹' U : Set ↥W) :=
        hUo.preimage continuous_subtype_val
      obtain ⟨w, hwU, hwE⟩ :=
        mem_closure_iff.mp (interior_subset hzG) (Subtype.val ⁻¹' U) hUpre_open hzU
      exact ⟨w.1, hwU, hwE⟩
    have hy_int : y.1 ∈ interior (closure (E k)) :=
      interior_maximal hG_sub hGo_amb ⟨y, hy, rfl⟩
    rw [hEnd k] at hy_int
    exact hy_int
  have hmW : IsMeagre (univ : Set ↥W) := by
    refine (isMeagre_iUnion fun k ↦ (hEndW k).isMeagre).mono fun y _ ↦ ?_
    obtain ⟨k, hyk⟩ := mem_iUnion.mp (hEcov (mem_univ y.1))
    exact mem_iUnion.mpr ⟨k, hyk⟩
  have hW_ne : (univ : Set ↥W).Nonempty :=
    ⟨⟨⟨-1, Or.inl (by norm_num)⟩, by change (-1 : ℝ) < 0; norm_num⟩, trivial⟩
  exact baireSpace_iff_forall_isOpen_nonempty_not_isMeagre.mp inferInstance
    (univ : Set ↥W) isOpen_univ hW_ne hmW

/-- Second-mover Alice has no winning strategy on `MixedCategoryReal`, separating Definition-style
second-mover play from first-mover play on a genuine nonempty metric subspace of $\mathbb{R}$. -/
theorem not_hasWinningSecondMoverStrategy_mixedCategoryReal :
    ¬ HasWinningBanachMazurStrategyII (∅ : Set MixedCategoryReal) :=
  fun h ↦ not_isMeagre_univ_mixedCategoryReal (hasWinningSecondMoverStrategy_iff_isMeagre_univ.mp h)

/-! ### Concrete benchmarks on $\mathbb{R}$ and $\mathbb{Q}$ -/

/-- On the complete metric Baire space $\mathbb{R}$, neither first-mover nor second-mover Alice has
a winning strategy in the Banach–Mazur game, whereas Bob has a winning strategy
(`IsChoquetSpace ℝ`). -/
theorem not_alice_wins_real :
    (¬ ∃ σ : ChoquetPlayerOneStrategy ℝ, σ.IsWinning) ∧
    ¬ HasWinningBanachMazurStrategyII (∅ : Set ℝ) ∧
    IsChoquetSpace ℝ :=
  ⟨not_exists_winning_firstMoverStrategy_of_baireSpace,
   not_hasWinningSecondMoverStrategy_of_baireSpace,
   inferInstance⟩

/-- On the nonempty metric meagre space $\mathbb{Q}$, both first-mover and second-mover Alice have
winning strategies in the Banach–Mazur game, and $\mathbb{Q}$ is not a Baire space. -/
theorem alice_wins_rat :
    (∃ σ : ChoquetPlayerOneStrategy ℚ, σ.IsWinning) ∧
    HasWinningBanachMazurStrategyII (∅ : Set ℚ) ∧
    ¬ BaireSpace ℚ :=
  ⟨alice_hasWinningFirstMoverStrategy_of_isMeagre isMeagre_univ_rat,
   alice_hasWinningSecondMoverStrategy_of_isMeagre isMeagre_univ_rat,
   not_baireSpace_rat⟩

end Papers.arxiv_1710_02229
