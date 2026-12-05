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

public import Papers.arxiv_1704_08705.SmallTreeDecomp
public import Papers.arxiv_1704_08705.TreeContractionFOM
import Mathlib.Tactic.Linarith

/-!
# FOM Computability of `O(n / log n)` Binary Hierarchical Definitions (Proposition 4.4)

Completes Section 4.2 of `arXiv:1704.08705`:

* FOM arithmetic helpers (`addEqFOM`, `mulEqFOM`, `divVarEqFOM`, `divConstEqFOM`, `critParamEqFOM`).
* FOM definability of `subtreeSize - 1`, `critRank`, `IsMCritical`, `critCore`, `IsCritAuxLeaf`,
  `critLeaves`, the critical binary tree interpretation `critTreeInterp`, lifted `CP(T_C)`, and
  canonical bridge subpatterns `Q`.
* **Proposition 4.4 (`prop-n/log n`)**: `smallHierDef_binary_fomComputable`.
-/

public section

namespace Papers.arxiv_1704_08705

open FirstOrder Language Structure

/-! ### FOM arithmetic helpers (`+`, `*`, `/`, constant division, `critParam`) -/

section FOMArith

variable {L : FirstOrder.Language} [L.IsRelational] {α : Type}

/-- FOM formula expressing `x.val + y.val = z.val` on `Fin n`. -/
noncomputable def addEqFOM (x y z : α) : FOMFormula L α :=
  FOMFormula.and (FOMFormula.not (FOMFormula.lt z x))
    (FOMFormula.countEq1
      (FOMFormula.and (FOMFormula.not (FOMFormula.lt none (some x)))
        (FOMFormula.lt none (some z))) y)

theorem realize_addEqFOM {n : ℕ} (hn : 0 < n) [L.Structure (Fin n)] (x y z : α) (env : α → Fin n) :
    (addEqFOM (L := L) x y z).Realize env ↔ (env x).val + (env y).val = (env z).val := by
  classical
  unfold addEqFOM
  simp only [FOMFormula.realize_and, FOMFormula.realize_not, FOMFormula.realize_lt,
    FOMFormula.realize_countEq1 hn, Option.elim_some, Option.elim_none, Fin.lt_def, not_lt]
  have hcard : ∀ (a c : Fin n), a.val ≤ c.val →
      (Finset.univ.filter fun t : Fin n => a.val ≤ t.val ∧ t.val < c.val).card = c.val - a.val := by
    intro a c hac
    let S := Finset.univ.filter fun t : Fin n => a.val ≤ t.val ∧ t.val < c.val
    have hbij : S.card = (Finset.Ico a.val c.val).card := by
      refine Finset.card_bij (fun t _ => t.val)
        (fun t ht => Finset.mem_Ico.mpr (Finset.mem_filter.mp ht).2)
        (fun t₁ _ t₂ _ h => Fin.ext h)
        (fun k hk => ?_)
      obtain ⟨h1, h2⟩ := Finset.mem_Ico.mp hk
      exact ⟨⟨k, lt_trans h2 c.isLt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, h2⟩, rfl⟩
    rw [hbij, Nat.card_Ico]
  constructor
  · rintro ⟨hxz, hcnt⟩
    rw [hcard _ _ hxz] at hcnt; omega
  · intro heq
    have hxz : (env x).val ≤ (env z).val := by omega
    refine ⟨hxz, ?_⟩
    rw [hcard _ _ hxz]; omega

/-- FOM formula expressing `a.val * b.val = c.val` on `Fin n` via 2-tuple counting. -/
noncomputable def mulEqFOM (a b c : α) : FOMFormula L α :=
  FOMFormula.ex (FOMFormula.and (FOMFormula.isZero none)
    ((FOMFormula.countEq 2
      (FOMFormula.and
        (FOMFormula.lt (.inr (0 : Fin 2)) (.inl (some a)))
        (FOMFormula.lt (.inr (1 : Fin 2)) (.inl (some b))))).relabel
      (Sum.elim id fun j : Fin 2 => if j.val = 0 then none else some c)))

theorem realize_mulEqFOM {n : ℕ} (hn : 0 < n) [L.Structure (Fin n)] (a b c : α) (env : α → Fin n) :
    (mulEqFOM (L := L) a b c).Realize env ↔ (env a).val * (env b).val = (env c).val := by
  classical
  unfold mulEqFOM
  simp only [FOMFormula.realize_ex, FOMFormula.realize_and, FOMFormula.realize_isZero,
    FOMFormula.realize_relabel, Option.elim_none]
  constructor
  · rintro ⟨z, hz, hcnt⟩
    have hcomp : ((Option.elim · z env) ∘
        Sum.elim id (fun j : Fin 2 => if j.val = 0 then none else some c)) =
        Sum.elim (Option.elim · z env) (fun j : Fin 2 => if j.val = 0 then z else env c) := by
      funext s; cases s with
      | inl _ => rfl
      | inr j => fin_cases j <;> rfl
    rw [hcomp, FOMFormula.realize_countEq hn] at hcnt
    have hlex : Cslib.Logic.FO.Ordered.lexRank
        (fun j : Fin 2 => if j.val = 0 then z else env c) = (env c).val := by
      rw [Cslib.Logic.FO.Ordered.lexRank_apply]
      simp [Fin.sum_univ_two, hz]
    have hcard : (Finset.univ.filter fun y : Fin 2 → Fin n =>
        (FOMFormula.and
          (FOMFormula.lt (L := L) (.inr (0 : Fin 2)) (.inl (some a)))
          (FOMFormula.lt (L := L) (.inr (1 : Fin 2)) (.inl (some b)))).Realize
          (Sum.elim (Option.elim · z env) y)).card = (env a).val * (env b).val := by
      let S := Finset.univ.filter fun y : Fin 2 → Fin n =>
        (y 0).val < (env a).val ∧ (y 1).val < (env b).val
      have hSe : (Finset.univ.filter fun y : Fin 2 → Fin n =>
          (FOMFormula.and
            (FOMFormula.lt (L := L) (.inr (0 : Fin 2)) (.inl (some a)))
            (FOMFormula.lt (L := L) (.inr (1 : Fin 2)) (.inl (some b)))).Realize
            (Sum.elim (Option.elim · z env) y)) = S := by
        ext y
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, FOMFormula.realize_and,
          FOMFormula.realize_lt, Sum.elim_inl, Sum.elim_inr, Option.elim_some]
        rfl
      rw [hSe]
      have hbij : S.card = (Finset.Iio (env a) ×ˢ Finset.Iio (env b)).card := by
        refine Finset.card_bij (fun y _ => (y 0, y 1))
          (fun y hy => by
            obtain ⟨h0, h1⟩ := (Finset.mem_filter.mp hy).2
            exact Finset.mem_product.mpr ⟨Finset.mem_Iio.mpr h0, Finset.mem_Iio.mpr h1⟩)
          (fun y₁ _ y₂ _ h => funext fun j => by
            fin_cases j
            · exact congrArg Prod.fst h
            · exact congrArg Prod.snd h)
          (fun p hp => by
            obtain ⟨h0, h1⟩ := Finset.mem_product.mp hp
            refine ⟨fun j => if j.val = 0 then p.1 else p.2,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.lt_def.mp (Finset.mem_Iio.mp h0),
                Fin.lt_def.mp (Finset.mem_Iio.mp h1)⟩, rfl⟩)
      rw [hbij, Finset.card_product, Fin.card_Iio, Fin.card_Iio]
    rw [hcard, hlex] at hcnt
    exact hcnt
  · intro heq
    refine ⟨⟨0, hn⟩, rfl, ?_⟩
    have hcomp : ((Option.elim · ⟨0, hn⟩ env) ∘
        Sum.elim id (fun j : Fin 2 => if j.val = 0 then none else some c)) =
        Sum.elim (Option.elim · ⟨0, hn⟩ env)
          (fun j : Fin 2 => if j.val = 0 then ⟨0, hn⟩ else env c) := by
      funext s; cases s with
      | inl _ => rfl
      | inr j => fin_cases j <;> rfl
    rw [hcomp, FOMFormula.realize_countEq hn]
    have hlex : Cslib.Logic.FO.Ordered.lexRank
        (fun j : Fin 2 => if j.val = 0 then (⟨0, hn⟩ : Fin n) else env c) = (env c).val := by
      rw [Cslib.Logic.FO.Ordered.lexRank_apply]
      simp [Fin.sum_univ_two]
    have hcard : (Finset.univ.filter fun y : Fin 2 → Fin n =>
        (FOMFormula.and
          (FOMFormula.lt (L := L) (.inr (0 : Fin 2)) (.inl (some a)))
          (FOMFormula.lt (L := L) (.inr (1 : Fin 2)) (.inl (some b)))).Realize
          (Sum.elim (Option.elim · ⟨0, hn⟩ env) y)).card = (env a).val * (env b).val := by
      let S := Finset.univ.filter fun y : Fin 2 → Fin n =>
        (y 0).val < (env a).val ∧ (y 1).val < (env b).val
      have hSe : (Finset.univ.filter fun y : Fin 2 → Fin n =>
          (FOMFormula.and
            (FOMFormula.lt (L := L) (.inr (0 : Fin 2)) (.inl (some a)))
            (FOMFormula.lt (L := L) (.inr (1 : Fin 2)) (.inl (some b)))).Realize
            (Sum.elim (Option.elim · ⟨0, hn⟩ env) y)) = S := by
        ext y
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, FOMFormula.realize_and,
          FOMFormula.realize_lt, Sum.elim_inl, Sum.elim_inr, Option.elim_some]
        rfl
      rw [hSe]
      have hbij : S.card = (Finset.Iio (env a) ×ˢ Finset.Iio (env b)).card := by
        refine Finset.card_bij (fun y _ => (y 0, y 1))
          (fun y hy => by
            obtain ⟨h0, h1⟩ := (Finset.mem_filter.mp hy).2
            exact Finset.mem_product.mpr ⟨Finset.mem_Iio.mpr h0, Finset.mem_Iio.mpr h1⟩)
          (fun y₁ _ y₂ _ h => funext fun j => by
            fin_cases j
            · exact congrArg Prod.fst h
            · exact congrArg Prod.snd h)
          (fun p hp => by
            obtain ⟨h0, h1⟩ := Finset.mem_product.mp hp
            refine ⟨fun j => if j.val = 0 then p.1 else p.2,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.lt_def.mp (Finset.mem_Iio.mp h0),
                Fin.lt_def.mp (Finset.mem_Iio.mp h1)⟩, rfl⟩)
      rw [hbij, Finset.card_product, Fin.card_Iio, Fin.card_Iio]
    rw [hcard, hlex, heq]

/-- FOM formula expressing `q.val = x.val / m.val` (assuming `0 < m.val`). -/
noncomputable def divVarEqFOM (q x m : α) : FOMFormula L α :=
  FOMFormula.ex (FOMFormula.ex (FOMFormula.and
    (mulEqFOM (some (some q)) (some (some m)) (some none))
    (FOMFormula.and (FOMFormula.lt none (some (some m)))
      (addEqFOM (some none) none (some (some x))))))

theorem realize_divVarEqFOM {n : ℕ} (hn : 0 < n) [L.Structure (Fin n)] (q x m : α)
    (env : α → Fin n) (hm : 0 < (env m).val) :
    (divVarEqFOM (L := L) q x m).Realize env ↔ (env q).val = (env x).val / (env m).val := by
  unfold divVarEqFOM
  simp only [FOMFormula.realize_ex, FOMFormula.realize_and, realize_mulEqFOM hn,
    FOMFormula.realize_lt, realize_addEqFOM hn, Option.elim_some, Option.elim_none, Fin.lt_def]
  constructor
  · rintro ⟨y, r, hy, hr, hadd⟩
    have hx : (env x).val = (env m).val * (env q).val + r.val := by rw [← hadd, ← hy, mul_comm]
    rw [hx, Nat.mul_add_div hm, Nat.div_eq_of_lt hr, add_zero]
  · intro hq
    have hmul_le : (env q).val * (env m).val ≤ (env x).val := by
      rw [hq]; exact Nat.div_mul_le_self _ _
    have hmod_lt : (env x).val % (env m).val < (env m).val := Nat.mod_lt _ hm
    have hmod_le : (env x).val % (env m).val ≤ (env x).val := Nat.mod_le _ _
    refine ⟨⟨(env q).val * (env m).val, lt_of_le_of_lt hmul_le (env x).isLt⟩,
      ⟨(env x).val % (env m).val, lt_of_le_of_lt hmod_le (env x).isLt⟩, rfl, hmod_lt, ?_⟩
    dsimp only
    have := Nat.div_add_mod (env x).val (env m).val
    rw [hq, mul_comm]; exact this

/-- FO formula expressing `(env x).val = c` for a compile-time constant `c : ℕ`. -/
def natConstEqFOM : ∀ (_c : ℕ) {α : Type}, α → FOMFormula L α
  | 0, _, x => FOMFormula.isZero x
  | c + 1, _, x => FOMFormula.ex (FOMFormula.and (natConstEqFOM c none)
      (FOMFormula.isSucc none (some x)))

omit [L.IsRelational] in
theorem realize_natConstEqFOM {n : ℕ} [L.Structure (Fin n)] (c : ℕ) {α : Type} (x : α)
    (env : α → Fin n) :
    (natConstEqFOM (L := L) c x).Realize env ↔ (env x).val = c := by
  induction c generalizing α with
  | zero => simp [natConstEqFOM, FOMFormula.realize_isZero]
  | succ c ih =>
      simp only [natConstEqFOM, FOMFormula.realize_ex, FOMFormula.realize_and, ih,
        FOMFormula.realize_isSucc, Option.elim_some, Option.elim_none]
      constructor
      · rintro ⟨y, hy, hs⟩; omega
      · intro hx; exact ⟨⟨c, by omega⟩, rfl, by dsimp; omega⟩

/-- FOM formula expressing `D * q.val = y.val` for a compile-time constant `D : ℕ`. -/
noncomputable def mulConstEqFOM : ∀ (_D : ℕ) {α : Type}, α → α → FOMFormula L α
  | 0, _, _, y => FOMFormula.isZero y
  | D + 1, _, q, y => FOMFormula.ex (FOMFormula.and (mulConstEqFOM D (some q) none)
      (addEqFOM none (some q) (some y)))

theorem realize_mulConstEqFOM {n : ℕ} (hn : 0 < n) [L.Structure (Fin n)] (D : ℕ) {α : Type}
    (q y : α) (env : α → Fin n) :
    (mulConstEqFOM (L := L) D q y).Realize env ↔ D * (env q).val = (env y).val := by
  induction D generalizing α with
  | zero => simp [mulConstEqFOM, FOMFormula.realize_isZero, eq_comm]
  | succ D ih =>
      simp only [mulConstEqFOM, FOMFormula.realize_ex, FOMFormula.realize_and, ih,
        realize_addEqFOM hn, Option.elim_some, Option.elim_none]
      constructor
      · rintro ⟨z, hz, ha⟩; rw [Nat.succ_mul]; omega
      · intro h
        have hlt : D * (env q).val < n := by
          have : D * (env q).val ≤ (D + 1) * (env q).val :=
            Nat.mul_le_mul_right _ (Nat.le_succ D)
          omega
        exact ⟨⟨D * (env q).val, hlt⟩, rfl, by rw [Nat.succ_mul] at h; exact h⟩

/-- FO formula expressing `y.val + r = k.val` for a compile-time constant `r : ℕ`. -/
def addConstEqFOM : ∀ (_r : ℕ) {α : Type}, α → α → FOMFormula L α
  | 0, _, y, k => FOMFormula.eq y k
  | r + 1, _, y, k => FOMFormula.ex (FOMFormula.and (addConstEqFOM r (some y) none)
      (FOMFormula.isSucc none (some k)))

omit [L.IsRelational] in
theorem realize_addConstEqFOM {n : ℕ} [L.Structure (Fin n)] (r : ℕ) {α : Type} (y k : α)
    (env : α → Fin n) :
    (addConstEqFOM (L := L) r y k).Realize env ↔ (env y).val + r = (env k).val := by
  induction r generalizing α with
  | zero => simp [addConstEqFOM, FOMFormula.realize_eq, Fin.ext_iff]
  | succ r ih =>
      simp only [addConstEqFOM, FOMFormula.realize_ex, FOMFormula.realize_and, ih,
        FOMFormula.realize_isSucc, Option.elim_some, Option.elim_none]
      constructor
      · rintro ⟨z, hz, hs⟩; omega
      · intro h; exact ⟨⟨(env y).val + r, by omega⟩, rfl, by omega⟩

/-- FOM formula expressing `q.val = k.val / D` for a compile-time positive constant `D`. -/
noncomputable def divConstEqFOM (D : ℕ) (q k : α) : FOMFormula L α :=
  FOMFormula.ex (FOMFormula.and (mulConstEqFOM D (some q) none)
    (FOMFormula.iOr fun r : Fin D => addConstEqFOM r.val none (some k)))

theorem realize_divConstEqFOM {n : ℕ} (hn : 0 < n) [L.Structure (Fin n)] {D : ℕ} (hD : 0 < D)
    (q k : α) (env : α → Fin n) :
    (divConstEqFOM (L := L) D q k).Realize env ↔ (env q).val = (env k).val / D := by
  unfold divConstEqFOM
  simp only [FOMFormula.realize_ex, FOMFormula.realize_and, realize_mulConstEqFOM hn,
    FOMFormula.realize_iOr, realize_addConstEqFOM, Option.elim_some, Option.elim_none]
  constructor
  · rintro ⟨y, hy, r, hr⟩
    have hk : (env k).val = D * (env q).val + r.val := by omega
    rw [hk, Nat.mul_add_div hD, Nat.div_eq_of_lt r.isLt, add_zero]
  · intro hq
    have hmul_le : D * (env q).val ≤ (env k).val := by
      rw [hq, mul_comm]; exact Nat.div_mul_le_self _ _
    refine ⟨⟨D * (env q).val, lt_of_le_of_lt hmul_le (env k).isLt⟩, rfl,
      ⟨(env k).val % D, Nat.mod_lt _ hD⟩, ?_⟩
    dsimp only
    rw [hq]; exact Nat.div_add_mod (env k).val D

/-- FOM formula expressing `m.val = critParam A n` (holds on `Fin n` iff `m.val = critParam A n`,
which is satisfiable for all `n ≥ 3`). -/
noncomputable def critParamEqFOM (A : Type*) [Fintype A] (m : α) : FOMFormula L α :=
  let D := 2 * KOrderedTree.patCodeBits A
  -- `nmax = n - 1`
  let isMax (x : Option α) : FOMFormula L (Option α) :=
    FOMFormula.all (FOMFormula.not (FOMFormula.lt (some x) none))
  -- `kn = Nat.log 2 (n - 1)`
  let isLogMax (nmax kn : Option (Option α)) : FOMFormula L (Option (Option α)) :=
    FOMFormula.or
      (FOMFormula.and (FOMFormula.isZero nmax) (FOMFormula.isZero kn))
      (FOMFormula.and (FOMFormula.bit nmax kn)
        (FOMFormula.all (FOMFormula.imp (FOMFormula.lt (some kn) none)
          (FOMFormula.not (FOMFormula.bit (some nmax) none)))))
  FOMFormula.ex (FOMFormula.and (isMax none)
    (FOMFormula.ex (FOMFormula.and (isLogMax (some none) none)
      (FOMFormula.ex (FOMFormula.and (divConstEqFOM D none (some none))
        (FOMFormula.ex (FOMFormula.and (natConstEqFOM 2 none)
          (FOMFormula.or
            (FOMFormula.and (FOMFormula.lt (some none) none)
              (FOMFormula.eq (some (some (some (some m)))) none))
            (FOMFormula.and (FOMFormula.not (FOMFormula.lt (some none) none))
              (FOMFormula.eq (some (some (some (some m)))) (some none)))))))))))

theorem realize_critParamEqFOM (A : Type*) [Fintype A] {n : ℕ} (hn : 0 < n) [L.Structure (Fin n)]
    (m : α) (env : α → Fin n) :
    (critParamEqFOM (L := L) A m).Realize env ↔ (env m).val = KOrderedTree.critParam A n := by
  have hD : 0 < 2 * KOrderedTree.patCodeBits A :=
    Nat.mul_pos (by decide) (KOrderedTree.patCodeBits_pos A)
  have hmax_iff : ∀ x : Fin n, (∀ y : Fin n, ¬ x.val < y.val) ↔ x.val = n - 1 := fun x => by
    constructor
    · intro h; by_contra hne
      exact h ⟨n - 1, by omega⟩ (by dsimp; omega)
    · intro hx y; have := y.isLt; omega
  have hlog_iff : ∀ k : Fin n,
      ((n - 1 = 0 ∧ k.val = 0) ∨
        ((n - 1).testBit k.val = true ∧
          ∀ j : Fin n, k.val < j.val → ¬ (n - 1).testBit j.val = true)) ↔
      k.val = Nat.log 2 (n - 1) := by
    intro k
    by_cases hn1 : n = 1
    · subst hn1; simp
    · have hpos : 0 < n - 1 := by omega
      constructor
      · rintro (⟨h0, _⟩ | ⟨hb, hmax⟩)
        · omega
        · have h1 : 2 ^ k.val ≤ n - 1 := Nat.ge_two_pow_of_testBit hb
          have h2 : n - 1 < 2 ^ (k.val + 1) := by
            by_contra hge
            have hle : k.val + 1 ≤ Nat.log 2 (n - 1) := Nat.le_log_of_pow_le (by decide) (by omega)
            have hlt : Nat.log 2 (n - 1) < n := lt_trans (Nat.log_lt_self 2 (by omega)) (by omega)
            exact hmax ⟨Nat.log 2 (n - 1), hlt⟩ (by dsimp; omega) (testBit_log_two hpos)
          exact (Nat.log_eq_iff (by omega)).mpr ⟨h1, h2⟩ |>.symm
      · intro hk
        right; rw [hk]
        refine ⟨testBit_log_two hpos, fun j hj hbj => ?_⟩
        have h1 : 2 ^ j.val ≤ n - 1 := Nat.ge_two_pow_of_testBit hbj
        have h2 : n - 1 < 2 ^ (Nat.log 2 (n - 1) + 1) := Nat.lt_pow_succ_log_self (by decide) _
        have h3 : 2 ^ (Nat.log 2 (n - 1) + 1) ≤ 2 ^ j.val := Nat.pow_le_pow_right (by decide) hj
        omega
  unfold critParamEqFOM; rw [KOrderedTree.critParam_eq]
  simp only [FOMFormula.realize_ex, FOMFormula.realize_and, FOMFormula.realize_all,
    FOMFormula.realize_not, FOMFormula.realize_lt, FOMFormula.realize_or,
    FOMFormula.realize_isZero, FOMFormula.realize_bit, FOMFormula.realize_imp,
    realize_divConstEqFOM hn hD, realize_natConstEqFOM, FOMFormula.realize_eq,
    Option.elim_some, Option.elim_none, Fin.lt_def, hmax_iff]
  constructor
  · rintro ⟨nmax, hnmax, kn, hkn, q, hq, two, htwo, hbranch⟩
    rw [hnmax] at hkn
    have hkn' : kn.val = Nat.log 2 (n - 1) := (hlog_iff kn).mp hkn
    rw [hkn'] at hq
    rcases hbranch with ⟨hlt, heq⟩ | ⟨hge, heq⟩
    · rw [heq, htwo]; rw [hq, htwo] at hlt; omega
    · rw [heq, hq]; rw [hq, htwo] at hge; omega
  · intro hm
    have hge2 : 2 ≤ (env m).val := by omega
    have h2lt : 2 < n := lt_of_le_of_lt hge2 (env m).isLt
    have hkn_lt : Nat.log 2 (n - 1) < n := by
      by_cases h1 : n - 1 = 0
      · simp [h1, hn]
      · exact lt_trans (Nat.log_lt_self 2 (by omega)) (by omega)
    have hq_lt : Nat.log 2 (n - 1) / (2 * KOrderedTree.patCodeBits A) < n :=
      lt_of_le_of_lt (Nat.div_le_self _ _) hkn_lt
    refine ⟨⟨n - 1, by omega⟩, rfl, ⟨Nat.log 2 (n - 1), hkn_lt⟩, (hlog_iff _).mpr rfl,
      ⟨Nat.log 2 (n - 1) / (2 * KOrderedTree.patCodeBits A), hq_lt⟩, rfl, ⟨2, h2lt⟩, rfl, ?_⟩
    by_cases hlt : Nat.log 2 (n - 1) / (2 * KOrderedTree.patCodeBits A) < 2
    · left; refine ⟨hlt, Fin.ext ?_⟩; dsimp; omega
    · right; refine ⟨hlt, Fin.ext ?_⟩; dsimp; omega

end FOMArith

/-! ### Critical tree interpretation and Proposition 4.4 (`prop-n/log n`) -/

section SmallDecompFOM

variable {A : Type*}

/-- FOM formula expressing `q.val = T.critRank m.val v`. -/
noncomputable def critRankEqFOM {α : Type} (m v q : α) : FOMFormula (treeAncLanguage 2 A) α :=
  FOMFormula.ex (FOMFormula.and
    (FOMFormula.countEq1 (treeProperAncFOM (some v) none) none)
    (divVarEqFOM (some q) none (some m)))

theorem realize_critRankEqFOM {n : ℕ} (T : KOrderedTree 2 A n) {α : Type} (m v q : α)
    (env : α → Fin n) (hm : 0 < (env m).val) :
    (critRankEqFOM (A := A) m v q).Realize (inst := T.toAncStructure) env ↔
      (env q).val = T.critRank (env m).val (env v) := by
  let _ := T.toAncStructure
  classical
  have hcnt : (Finset.univ.filter fun x : Fin n => T.ProperAnc (env v) x).card =
      T.subtreeSize (env v) - 1 := by
    have heq : (Finset.univ.filter fun x : Fin n => T.ProperAnc (env v) x) =
        ((Pattern.subtree (env v)).coveredSet T).erase (env v) := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase,
        Pattern.mem_coveredSet, Pattern.covers_subtree, T.properAnc_iff, ne_comm, and_comm]
    rw [heq, Finset.card_erase_of_mem
      ((Pattern.mem_coveredSet T (Pattern.subtree (env v)) (env v)).mpr (T.anc_refl _)),
      T.subtreeSize_eq_card]
  rw [KOrderedTree.critRank_eq_div]
  unfold critRankEqFOM
  simp only [FOMFormula.realize_ex, FOMFormula.realize_and,
    FOMFormula.realize_countEq1 T.size_pos, realize_treeProperAncFOM,
    Option.elim_some, Option.elim_none, hcnt]
  constructor
  · rintro ⟨s, hs, hq⟩
    rw [realize_divVarEqFOM T.size_pos (some q) none (some m) (Option.elim · s env) hm] at hq
    simp only [Option.elim_some, Option.elim_none] at hq
    rw [hq, ← hs]
  · intro hq
    have hlt : T.subtreeSize (env v) - 1 < n := by
      have hpos := T.subtreeSize_pos (env v)
      have hle := T.subtreeSize_le (env v)
      omega
    refine ⟨⟨T.subtreeSize (env v) - 1, hlt⟩, rfl, ?_⟩
    rw [realize_divVarEqFOM T.size_pos (some q) none (some m)
      (Option.elim · ⟨T.subtreeSize (env v) - 1, hlt⟩ env) hm]
    simpa only [Option.elim_some, Option.elim_none] using hq

variable [Fintype A]

/-- FOM formula expressing `T.IsMCritical (critParam A n) v`. -/
noncomputable def isMCriticalFOM {α : Type} (v : α) : FOMFormula (treeAncLanguage 2 A) α :=
  FOMFormula.ex (FOMFormula.and (critParamEqFOM A none)
    (FOMFormula.and (FOMFormula.not (treeIsLeafFOM (some v)))
      (FOMFormula.iAnd fun d : Fin 2 => FOMFormula.all (FOMFormula.imp
        (treeEdgeFOM d (some (some v)) none)
        (FOMFormula.ex (FOMFormula.ex (FOMFormula.and
          (critRankEqFOM (some (some (some none))) (some (some (some (some v)))) (some none))
          (FOMFormula.and
            (critRankEqFOM (some (some (some none))) (some (some none)) none)
            (FOMFormula.lt none (some none))))))))))

theorem realize_isMCriticalFOM {n : ℕ} (T : KOrderedTree 2 A n) {α : Type} (v : α)
    (env : α → Fin n) :
    (isMCriticalFOM (A := A) v).Realize (inst := T.toAncStructure) env ↔
      T.IsMCritical (KOrderedTree.critParam A n) (env v) := by
  let _ := T.toAncStructure
  unfold isMCriticalFOM; rw [KOrderedTree.isMCritical_iff]
  simp only [FOMFormula.realize_ex, FOMFormula.realize_and,
    realize_critParamEqFOM A T.size_pos, FOMFormula.realize_not, realize_treeIsLeafFOM,
    FOMFormula.realize_iAnd, FOMFormula.realize_all, FOMFormula.realize_imp,
    realize_treeEdgeFOM, Option.elim_some, Option.elim_none]
  constructor
  · rintro ⟨m, hm, hnl, hall⟩
    have hm_pos : 0 < m.val := hm ▸ KOrderedTree.critParam_pos A n
    refine ⟨hnl, fun d c hdc => ?_⟩
    obtain ⟨qv, qc, hqv, hqc, hlt⟩ := hall d c hdc
    rw [realize_critRankEqFOM T _ _ _ _ hm_pos] at hqv hqc
    simp only [Option.elim_some, Option.elim_none, hm] at hqv hqc
    have hlt' : qc.val < qv.val := (FOMFormula.realize_lt _ _ _).mp hlt
    omega
  · rintro ⟨hnl, hall⟩
    -- Since `v` is not a leaf and has `critRank c < critRank v`, `critRank v ≥ 1`, hence
    -- `subtreeSize v - 1 ≥ critParam A n`, hence `critParam A n < n`!
    have hmlt : KOrderedTree.critParam A n < n := by
      have hpos : 0 < T.critRank (KOrderedTree.critParam A n) (env v) := by
        simp only [KOrderedTree.isLeaf_iff, not_forall] at hnl
        obtain ⟨d, hd⟩ := hnl
        cases hc : T.succ (env v) d with
        | none => exact absurd hc hd
        | some c => have := hall d c hc; omega
      have hle1 : KOrderedTree.critParam A n ≤ T.subtreeSize (env v) - 1 := by
        have hdm := Nat.div_mul_le_self (T.subtreeSize (env v) - 1) (KOrderedTree.critParam A n)
        rw [← T.critRank_eq_div] at hdm
        have hmul : 1 * KOrderedTree.critParam A n ≤
            T.critRank (KOrderedTree.critParam A n) (env v) * KOrderedTree.critParam A n :=
          Nat.mul_le_mul_right _ hpos
        omega
      have hle2 := T.subtreeSize_le (env v)
      have hvpos := T.subtreeSize_pos (env v)
      omega
    refine ⟨⟨KOrderedTree.critParam A n, hmlt⟩, rfl, hnl, fun d c hdc => ?_⟩
    have hm_pos : 0 < KOrderedTree.critParam A n := KOrderedTree.critParam_pos A n
    have hqv_lt : T.critRank (KOrderedTree.critParam A n) (env v) < n := by
      have h1 : T.critRank (KOrderedTree.critParam A n) (env v) ≤ T.subtreeSize (env v) - 1 := by
        rw [T.critRank_eq_div]; exact Nat.div_le_self _ _
      have h2 := T.subtreeSize_le (env v)
      have h3 := T.subtreeSize_pos (env v)
      omega
    have hlt_cr := hall d c hdc
    refine ⟨⟨T.critRank (KOrderedTree.critParam A n) (env v), hqv_lt⟩,
      ⟨T.critRank (KOrderedTree.critParam A n) c, lt_trans hlt_cr hqv_lt⟩, ?_, ?_, ?_⟩
    · rw [realize_critRankEqFOM T _ _ _ _ hm_pos]; rfl
    · rw [realize_critRankEqFOM T _ _ _ _ hm_pos]; rfl
    · exact (FOMFormula.realize_lt _ _ _).mpr hlt_cr

/-- FOM formula expressing `v ∈ T.critCore (critParam A n)`. -/
noncomputable def inCritCoreFOM {α : Type} (v : α) : FOMFormula (treeAncLanguage 2 A) α :=
  FOMFormula.or (treeIsRootFOM v) (isMCriticalFOM v)

theorem realize_inCritCoreFOM {n : ℕ} (T : KOrderedTree 2 A n) {α : Type} (v : α)
    (env : α → Fin n) :
    (inCritCoreFOM (A := A) v).Realize (inst := T.toAncStructure) env ↔
      env v ∈ T.critCore (KOrderedTree.critParam A n) := by
  let _ := T.toAncStructure
  simp only [inCritCoreFOM, KOrderedTree.mem_critCore, FOMFormula.realize_or,
    realize_treeIsRootFOM, realize_isMCriticalFOM]

/-- FOM formula expressing `T.IsCritAuxLeaf (critParam A n) l`. -/
noncomputable def isCritAuxLeafFOM {α : Type} (l : α) : FOMFormula (treeAncLanguage 2 A) α :=
  FOMFormula.and (treeIsLeafFOM l)
    (FOMFormula.ex (FOMFormula.and (inCritCoreFOM none)
      (FOMFormula.iOr fun d : Fin 2 => FOMFormula.ex (FOMFormula.and
        (treeEdgeFOM d (some none) none)
        (FOMFormula.and (treeAncFOM none (some (some l)))
          (FOMFormula.and
            (FOMFormula.all (FOMFormula.imp (inCritCoreFOM none)
              (FOMFormula.not (treeAncFOM (some none) none))))
            (FOMFormula.all (FOMFormula.imp
              (FOMFormula.and (treeIsLeafFOM none) (treeAncFOM (some none) none))
              (FOMFormula.not (FOMFormula.lt none (some (some (some l)))))))))))))

theorem realize_isCritAuxLeafFOM {n : ℕ} (T : KOrderedTree 2 A n) {α : Type} (l : α)
    (env : α → Fin n) :
    (isCritAuxLeafFOM (A := A) l).Realize (inst := T.toAncStructure) env ↔
      T.IsCritAuxLeaf (KOrderedTree.critParam A n) (env l) := by
  let _ := T.toAncStructure
  unfold isCritAuxLeafFOM; rw [KOrderedTree.isCritAuxLeaf_iff]
  simp only [FOMFormula.realize_and, realize_treeIsLeafFOM, FOMFormula.realize_ex,
    realize_inCritCoreFOM, FOMFormula.realize_iOr, realize_treeEdgeFOM, realize_treeAncFOM,
    FOMFormula.realize_all, FOMFormula.realize_imp, FOMFormula.realize_not, FOMFormula.realize_lt,
    Option.elim_some, Option.elim_none, not_lt, and_imp]

/-- FOM formula expressing `l ∈ T.critLeaves (critParam A n)`. -/
noncomputable def inCritLeavesFOM {α : Type} (l : α) : FOMFormula (treeAncLanguage 2 A) α :=
  FOMFormula.and (treeIsLeafFOM l) (FOMFormula.or (inCritCoreFOM l) (isCritAuxLeafFOM l))

theorem realize_inCritLeavesFOM {n : ℕ} (T : KOrderedTree 2 A n) {α : Type} (l : α)
    (env : α → Fin n) :
    (inCritLeavesFOM (A := A) l).Realize (inst := T.toAncStructure) env ↔
      env l ∈ T.critLeaves (KOrderedTree.critParam A n) := by
  let _ := T.toAncStructure
  simp only [inCritLeavesFOM, KOrderedTree.mem_critLeaves, KOrderedTree.mem_critAugVerts,
    FOMFormula.realize_and, realize_treeIsLeafFOM, FOMFormula.realize_or, realize_inCritCoreFOM,
    realize_isCritAuxLeafFOM]
  exact and_comm

end SmallDecompFOM

/-- 1-dimensional FOM interpretation mapping a full binary tree `T` to its critical binary tree
`T_C = T.critTree hFB (critParam A n)` (in ancestor representation). -/
noncomputable def critTreeInterp (A : Type*) [Fintype A] :
    FOMInterp (treeAncLanguage 2 A) (treeAncLanguage 2 A) 1 where
  domain := inducedVertOfFOM (inCritLeavesFOM (A := A) none) 0
  rel := fun {r} R => match r, R with
    | _, .edge d => inducedChildOfFOM (inCritLeavesFOM (A := A) none) d (0, 0) (1, 0)
    | _, .label a => treeLabelFOM a (0, 0)
    | _, .anc => treeAncFOM (0, 0) (1, 0)

section SmallDecompBridge

variable {A : Type*} [Fintype A]

theorem critTreeInterp_map {n : ℕ} (T : KOrderedTree 2 A n) (hFB : T.IsFullBinary) :
    let m := KOrderedTree.critParam A n
    ∃ hc : (critTreeInterp A).card T.toAncOrderedStruct = (T.inducedVerts (T.critLeaves m)).card,
      (∀ i, (critTreeInterp A).unrank T.toAncOrderedStruct i =
        fun _ => T.inducedEmb (T.critLeaves m) (Fin.cast hc i)) ∧
      (critTreeInterp A).mapOfPos T.toAncOrderedStruct
        (hc.symm ▸ (T.critTree hFB m).size_pos) = (T.critTree hFB m).toAncOrderedStruct := by
  let m := KOrderedTree.critParam A n
  let _ : (treeAncLanguage 2 A).Structure (Fin n) := T.toAncStructure
  have hL : ∀ (α : Type) (env : α → Fin n) (x : Fin n),
      (inCritLeavesFOM (A := A) none).Realize (Option.elim · x env) ↔ x ∈ T.critLeaves m :=
    fun _ env x => realize_inCritLeavesFOM T none (Option.elim · x env)
  obtain ⟨hc, hunr⟩ := FOMInterp.unrank_eq_of_strictMono (I := critTreeInterp A)
    (M := T.toAncOrderedStruct)
    (fun i _ => T.inducedEmb (T.critLeaves m) i)
    (fun i => (realize_inducedVertOfFOM T _ (T.critLeaves m) 0 _ (hL _ _)).mpr
      (T.inducedEmb_mem (T.critLeaves m) i))
    (fun x hx => by
      have hxV := (realize_inducedVertOfFOM T _ (T.critLeaves m) 0 _ (hL _ _)).mp hx
      obtain ⟨i, hi⟩ := T.exists_inducedEmb_eq (T.critLeaves m) hxV
      exact ⟨i, funext fun j => by rw [Subsingleton.elim j 0]; exact hi⟩)
    (fun i j hij => by
      have hlr : ∀ a : Fin (T.inducedVerts (T.critLeaves m)).card,
          Cslib.Logic.FO.Ordered.lexRank (fun _ : Fin 1 => T.inducedEmb (T.critLeaves m) a) =
            (T.inducedEmb (T.critLeaves m) a).val := fun a => by
        rw [Cslib.Logic.FO.Ordered.lexRank_apply]
        simp
      change Cslib.Logic.FO.Ordered.lexRank (fun _ : Fin 1 => T.inducedEmb (T.critLeaves m) i) <
        Cslib.Logic.FO.Ordered.lexRank (fun _ : Fin 1 => T.inducedEmb (T.critLeaves m) j)
      rw [hlr i, hlr j]
      exact (OrderEmbedding.lt_iff_lt (T.inducedEmb (T.critLeaves m))).mpr hij)
  refine ⟨hc, hunr, OrderedStruct.ext hc fun {r} R x => ?_⟩
  let env : Fin r × Fin 1 → Fin n :=
    fun p => (critTreeInterp A).unrank T.toAncOrderedStruct (x p.1) p.2
  have hux : ∀ p : Fin r, env (p, 0) = T.inducedEmb (T.critLeaves m) (Fin.cast hc (x p)) :=
    fun p => congrFun (hunr (x p)) 0
  cases R with
  | edge d =>
      change ((critTreeInterp A).rel (TreeAncRel.edge d)).Realize env ↔
        (T.critTree hFB m).succ (Fin.cast hc (x 0)) d = some (Fin.cast hc (x 1))
      rw [KOrderedTree.critTree_eq, T.inducedBinaryTree_succ_iff]
      simp only [critTreeInterp, realize_inducedChildOfFOM T _ (T.critLeaves m) d _ _ _ (hL _ _),
        hux]
  | label a =>
      change ((critTreeInterp A).rel (TreeAncRel.label a)).Realize env ↔
        (T.critTree hFB m).label (Fin.cast hc (x 0)) a
      rw [KOrderedTree.critTree_eq, T.inducedBinaryTree_label]
      simp only [critTreeInterp, realize_treeLabelFOM, hux]
  | anc =>
      change ((critTreeInterp A).rel TreeAncRel.anc).Realize env ↔
        (T.critTree hFB m).Anc (Fin.cast hc (x 0)) (Fin.cast hc (x 1))
      rw [KOrderedTree.critTree_eq, T.inducedBinaryTree_anc_iff]
      simp only [critTreeInterp, realize_treeAncFOM, hux]

/-- FOM formula expressing `Pattern.subtree v ∈ T.bridgeSubpats (critParam A n)`. -/
noncomputable def isBridgeSubPatFOM {α : Type} (v : α) : FOMFormula (treeAncLanguage 2 A) α :=
  FOMFormula.ex (FOMFormula.ex (FOMFormula.ex (FOMFormula.and
    (FOMFormula.iOr fun d : Fin 2 => FOMFormula.and
      (inducedChildOfFOM (inCritLeavesFOM (A := A) none) d (some (some none)) (some none))
      (treeEdgeFOM d (some (some none)) none))
    (FOMFormula.and (FOMFormula.not (FOMFormula.eq none (some none)))
      (FOMFormula.and (treeAncFOM none (some (some (some v))))
        (FOMFormula.and (FOMFormula.not (treeAncFOM (some none) (some (some (some v)))))
          (FOMFormula.not (treeProperAncFOM (some (some (some v))) (some none)))))))))

theorem realize_isBridgeSubPatFOM {n : ℕ} (T : KOrderedTree 2 A n) {α : Type} (v : α)
    (env : α → Fin n) :
    (isBridgeSubPatFOM (A := A) v).Realize (inst := T.toAncStructure) env ↔
      Pattern.subtree (env v) ∈ T.bridgeSubpats (KOrderedTree.critParam A n) := by
  let _ := T.toAncStructure
  classical
  let m := KOrderedTree.critParam A n
  have hL : ∀ (β : Type) (env' : β → Fin n) (x : Fin n),
      (inCritLeavesFOM (A := A) none).Realize (Option.elim · x env') ↔ x ∈ T.critLeaves m :=
    fun _ env' x => realize_inCritLeavesFOM T none (Option.elim · x env')
  unfold isBridgeSubPatFOM
  rw [KOrderedTree.mem_bridgeSubpats]
  simp only [FOMFormula.realize_ex, FOMFormula.realize_and, FOMFormula.realize_iOr,
    realize_inducedChildOfFOM T _ (T.critLeaves m) _ _ _ _ (hL _ _),
    realize_treeEdgeFOM, FOMFormula.realize_not, FOMFormula.realize_eq, realize_treeAncFOM,
    realize_treeProperAncFOM, Option.elim_some, Option.elim_none]
  constructor
  · rintro ⟨u, w, c, ⟨d, hic, huc⟩, hne, hcv, hnwv, hnvw⟩
    refine ⟨Pattern.context c w, ⟨u, d, w, c, hic, huc, hne, rfl⟩, env v, ⟨hcv, hnwv⟩, ?_⟩
    simp [KOrderedTree.maxSubpat_context, hnvw]
  · rintro ⟨b, ⟨u, d, w, c, hic, huc, hne, rfl⟩, v', ⟨hcv', hnwv'⟩, hsub⟩
    simp only [KOrderedTree.maxSubpat_context] at hsub
    split_ifs at hsub with hv'w
    injection hsub with hv_eq; subst hv_eq
    exact ⟨u, w, c, ⟨d, hic, huc⟩, hne, hcv', hnwv', hv'w⟩

/-- FOM formula expressing `Pattern.context v w ∈ T.bridgeSubpats (critParam A n)`. -/
noncomputable def isBridgeCtxPatFOM {α : Type} (v w : α) : FOMFormula (treeAncLanguage 2 A) α :=
  FOMFormula.ex (FOMFormula.ex (FOMFormula.and
    (FOMFormula.iOr fun d : Fin 2 => FOMFormula.and
      (inducedChildOfFOM (inCritLeavesFOM (A := A) none) d (some none) (some (some w)))
      (treeEdgeFOM d (some none) none))
    (FOMFormula.and (FOMFormula.not (FOMFormula.eq none (some (some w))))
      (FOMFormula.and (treeAncFOM none (some (some v)))
        (treeProperAncFOM (some (some v)) (some (some w)))))))

theorem realize_isBridgeCtxPatFOM {n : ℕ} (T : KOrderedTree 2 A n) {α : Type} (v w : α)
    (env : α → Fin n) :
    (isBridgeCtxPatFOM (A := A) v w).Realize (inst := T.toAncStructure) env ↔
      Pattern.context (env v) (env w) ∈ T.bridgeSubpats (KOrderedTree.critParam A n) := by
  let _ := T.toAncStructure
  classical
  let m := KOrderedTree.critParam A n
  have hL : ∀ (β : Type) (env' : β → Fin n) (x : Fin n),
      (inCritLeavesFOM (A := A) none).Realize (Option.elim · x env') ↔ x ∈ T.critLeaves m :=
    fun _ env' x => realize_inCritLeavesFOM T none (Option.elim · x env')
  unfold isBridgeCtxPatFOM
  rw [KOrderedTree.mem_bridgeSubpats]
  simp only [FOMFormula.realize_ex, FOMFormula.realize_and, FOMFormula.realize_iOr,
    realize_inducedChildOfFOM T _ (T.critLeaves m) _ _ _ _ (hL _ _),
    realize_treeEdgeFOM, FOMFormula.realize_not, FOMFormula.realize_eq, realize_treeAncFOM,
    realize_treeProperAncFOM, Option.elim_some, Option.elim_none]
  constructor
  · rintro ⟨u, c, ⟨d, hic, huc⟩, hne, hcv, hvw⟩
    have hnwv : ¬ T.Anc (env w) (env v) := fun h =>
      T.acyclic (env v) (T.properAnc_of_properAnc_of_anc hvw h)
    refine ⟨Pattern.context c (env w), ⟨u, d, env w, c, hic, huc, hne, rfl⟩, env v, ⟨hcv, hnwv⟩, ?_⟩
    simp [KOrderedTree.maxSubpat_context, hvw]
  · rintro ⟨b, ⟨u, d, w', c, hic, huc, hne, rfl⟩, v', ⟨hcv', _⟩, hctx⟩
    simp only [KOrderedTree.maxSubpat_context] at hctx
    split_ifs at hctx with hv'w
    injection hctx with hv_eq hw_eq; subst hv_eq; subst hw_eq
    exact ⟨u, c, ⟨d, hic, huc⟩, hne, hcv', hv'w⟩

end SmallDecompBridge

/-- Direct FOM formula for `Pattern.context x₀ x₁ ∈ CP(T)` on a full binary tree `T`. -/
private noncomputable def cpCtxPatFormula (A : Type*) :
    FOMFormula (treeAncLanguage 2 A) (Fin 2 × Fin 1) :=
  FOMFormula.ex (FOMFormula.and
    (contractRoundsEqFOM (A := A) none)
    (FOMFormula.ex (FOMFormula.and
      (FOMFormula.lt none (some none))
      (isContractionPatternAtFOM (A := A) none (some (some (0, 0))) (some (some (1, 0)))))))

/-- 1-dimensional FOM interpretation mapping a full binary tree `T` to `(T, smallHierDef T)`. -/
noncomputable def smallHierDefInterp (A : Type*) [Fintype A] :
    FOMInterp (treeAncLanguage 2 A) (hierDefLanguage 2 A) 1 where
  domain := .top
  rel := fun {r} R => match r, R with
    | _, .edge d => treeEdgeFOM d (0, 0) (1, 0)
    | _, .label a => treeLabelFOM a (0, 0)
    | _, .anc => treeAncFOM (0, 0) (1, 0)
    | _, .subPat => FOMFormula.or (treeIsRootFOM (0, 0)) (isBridgeSubPatFOM (0, 0))
    | _, .ctxPat => FOMFormula.or
        (FOMFormula.and
          (inducedVertOfFOM (inCritLeavesFOM (A := A) none) (0, 0))
          (FOMFormula.and
            (inducedVertOfFOM (inCritLeavesFOM (A := A) none) (1, 0))
            (((critTreeInterp A).onFormula (cpCtxPatFormula A)).relabel
              fun p : (Fin 2 × Fin 1) × Fin 1 => (p.1.1, p.2))))
        (isBridgeCtxPatFOM (0, 0) (1, 0))

theorem smallHierDefInterp_map {A : Type*} [Fintype A] {n : ℕ} (T : KOrderedTree 2 A n)
    (hFB : T.IsFullBinary) :
    ∃ hpos : 0 < (smallHierDefInterp A).card T.toAncOrderedStruct,
      (smallHierDefInterp A).mapOfPos T.toAncOrderedStruct hpos =
        (T.smallHierDef hFB (KOrderedTree.critParam_pos A n)).toOrderedStruct := by
  let m := KOrderedTree.critParam A n
  let _ : (treeAncLanguage 2 A).Structure (Fin n) := T.toAncStructure
  have hL : ∀ (β : Type) (env' : β → Fin n) (x : Fin n),
      (inCritLeavesFOM (A := A) none).Realize (Option.elim · x env') ↔ x ∈ T.critLeaves m :=
    fun _ env' x => realize_inCritLeavesFOM T none (Option.elim · x env')
  obtain ⟨hc, hunr⟩ := FOMInterp.unrank_eq_of_strictMono (I := smallHierDefInterp A)
    (M := T.toAncOrderedStruct)
    (fun i _ => i)
    (fun _ => by simp [smallHierDefInterp])
    (fun x _ => ⟨x 0, funext fun j => congrArg x (Subsingleton.elim 0 j)⟩)
    (fun _ _ h => by simpa [Cslib.Logic.FO.Ordered.lexRank_apply] using h)
  refine ⟨hc.symm ▸ T.size_pos, OrderedStruct.ext hc fun {r} R x => ?_⟩
  let env : Fin r × Fin 1 → Fin n :=
    fun p => (smallHierDefInterp A).unrank T.toAncOrderedStruct (x p.1) p.2
  have hux : ∀ p : Fin r, env (p, 0) = Fin.cast hc (x p) := fun p => congrFun (hunr (x p)) 0
  cases R with
  | edge d =>
      change ((smallHierDefInterp A).rel (HierDefRel.edge d)).Realize env ↔
        T.succ (Fin.cast hc (x 0)) d = some (Fin.cast hc (x 1))
      simp only [smallHierDefInterp, realize_treeEdgeFOM, hux]; rfl
  | label a =>
      change ((smallHierDefInterp A).rel (HierDefRel.label a)).Realize env ↔
        T.label (Fin.cast hc (x 0)) a
      simp only [smallHierDefInterp, realize_treeLabelFOM, hux]; rfl
  | anc =>
      change ((smallHierDefInterp A).rel HierDefRel.anc).Realize env ↔
        T.Anc (Fin.cast hc (x 0)) (Fin.cast hc (x 1))
      simp only [smallHierDefInterp, realize_treeAncFOM, hux]; rfl
  | subPat =>
      change ((smallHierDefInterp A).rel
        (HierDefRel.subPat : (hierDefLanguage 2 A).Relations 1)).Realize env ↔
        Pattern.subtree (Fin.cast hc (x 0)) ∈
          (T.smallHierDef hFB (KOrderedTree.critParam_pos A n)).patterns
      refine Iff.trans ?_ (KOrderedTree.mem_smallHierDef_patterns
        (KOrderedTree.critParam_pos A n)).symm
      simp only [smallHierDefInterp, FOMFormula.realize_or, realize_treeIsRootFOM,
        realize_isBridgeSubPatFOM, hux]
      refine or_congr ?_ Iff.rfl
      constructor
      · intro hrt
        rw [hrt]
        refine KOrderedTree.mem_cpCritPatterns.mpr ⟨.subtree (T.critTree hFB m).root,
          ((T.critTree hFB m).cpHierDef (T.critTree_isFullBinary hFB m)).root_mem, ?_⟩
        simp only [KOrderedTree.liftCritPat_subtree]
        congr 1
        exact T.inducedBinaryTree_root_eq hFB (T.critLeaves_sub_leaves m)
          (T.critLeaves_nonempty hFB m)
          (T.root_mem_inducedVerts_critLeaves hFB (KOrderedTree.critParam_pos A n))
      · intro hcp
        obtain ⟨pC, hpC, heq⟩ := KOrderedTree.mem_cpCritPatterns.mp hcp
        cases pC with
        | context _ _ => simp [KOrderedTree.liftCritPat_context] at heq
        | subtree i =>
            rw [KOrderedTree.cpHierDef_patterns] at hpC
            rcases Finset.mem_insert.mp hpC with hi | hmem
            · injection hi with hi'; subst hi'
              injection heq with hrt
              rw [← hrt]
              exact T.inducedBinaryTree_root_eq hFB (T.critLeaves_sub_leaves m)
                (T.critLeaves_nonempty hFB m)
                (T.root_mem_inducedVerts_critLeaves hFB (KOrderedTree.critParam_pos A n))
            · rw [KOrderedTree.mem_cpPatternsUpTo] at hmem
              obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, h⟩ := hmem
              cases h
  | ctxPat =>
      change ((smallHierDefInterp A).rel
        (HierDefRel.ctxPat : (hierDefLanguage 2 A).Relations 2)).Realize env ↔
        Pattern.context (Fin.cast hc (x 0)) (Fin.cast hc (x 1)) ∈
          (T.smallHierDef hFB (KOrderedTree.critParam_pos A n)).patterns
      refine Iff.trans ?_ (KOrderedTree.mem_smallHierDef_patterns
        (KOrderedTree.critParam_pos A n)).symm
      simp only [smallHierDefInterp, FOMFormula.realize_or, FOMFormula.realize_and,
        realize_inducedVertOfFOM T _ (T.critLeaves m) _ _ (hL _ _),
        FOMFormula.realize_relabel, realize_isBridgeCtxPatFOM, hux]
      refine or_congr ?_ Iff.rfl
      obtain ⟨hcC, hunrC, hmapC⟩ := critTreeInterp_map T hFB
      have hposC : 0 < (critTreeInterp A).card T.toAncOrderedStruct :=
        hcC.symm ▸ (T.critTree hFB m).size_pos
      let φCtx : FOMFormula (treeAncLanguage 2 A) (Fin 2 × Fin 1) := cpCtxPatFormula A
      have hcp_rel : ∀ i j : Fin (T.inducedVerts (T.critLeaves m)).card,
          ((critTreeInterp A).onFormula φCtx).Realize
            (fun p : (Fin 2 × Fin 1) × Fin 1 =>
              T.inducedEmb (T.critLeaves m) (if p.1.1 = 0 then i else j)) ↔
          Pattern.context i j ∈
            ((T.critTree hFB m).cpHierDef (T.critTree_isFullBinary hFB m)).patterns := by
        intro i j
        let v : Fin 2 × Fin 1 → Fin ((critTreeInterp A).card T.toAncOrderedStruct) :=
          fun p => Fin.cast hcC.symm (if p.1 = 0 then i else j)
        have hv_eq : (fun p : (Fin 2 × Fin 1) × Fin 1 =>
            (critTreeInterp A).unrank T.toAncOrderedStruct (v p.1) p.2) =
            fun p : (Fin 2 × Fin 1) × Fin 1 =>
              T.inducedEmb (T.critLeaves m) (if p.1.1 = 0 then i else j) := by
          funext ⟨p, c⟩
          have h1 := congrFun (hunrC (v p)) c
          simpa [v] using h1
        let _ : (treeAncLanguage 2 A).Structure (Fin T.toAncOrderedStruct.size) :=
          T.toAncOrderedStruct.input
        have hform := (critTreeInterp A).realize_onFormula T.toAncOrderedStruct hposC φCtx v
        change ((critTreeInterp A).onFormula φCtx).Realize
            (fun p : (Fin 2 × Fin 1) × Fin 1 =>
              (critTreeInterp A).unrank T.toAncOrderedStruct (v p.1) p.2) ↔ _ at hform
        rw [hv_eq] at hform
        refine hform.trans ?_
        let TC := T.critTree hFB m
        have hstruct : ((critTreeInterp A).mapOfPos T.toAncOrderedStruct hposC) =
            TC.toAncOrderedStruct := hmapC
        have htr : ∀ (M₁ M₂ : OrderedStruct (treeAncLanguage 2 A)) (heq : M₁ = M₂)
            (φ : FOMFormula (treeAncLanguage 2 A) (Fin 2 × Fin 1)) (w : Fin 2 × Fin 1 →
              Fin M₁.size),
            (let _ := M₁.input; φ.Realize w) ↔
            (let _ := M₂.input; φ.Realize fun p => Fin.cast (congrArg OrderedStruct.size heq) (w p))
              := by
          rintro M₁ _ rfl φ w; rfl
        have h1 := htr ((critTreeInterp A).mapOfPos T.toAncOrderedStruct hposC)
          TC.toAncOrderedStruct hstruct φCtx v
        have hcast_eq : (fun p : Fin 2 × Fin 1 =>
            Fin.cast (congrArg OrderedStruct.size hstruct) (v p)) =
            fun p => if p.1 = 0 then i else j := by
          funext p; exact Fin.ext rfl
        rw [hcast_eq] at h1
        refine h1.trans ?_
        -- Now evaluate `cpCtxPatFormula A` directly on `TC`
        let _ : (treeAncLanguage 2 A).Structure (Fin (T.inducedVerts (T.critLeaves m)).card) :=
          TC.toAncStructure
        change (cpCtxPatFormula A).Realize (fun p : Fin 2 × Fin 1 => if p.1 = 0 then i else j) ↔ _
        unfold cpCtxPatFormula
        have hFBC := T.critTree_isFullBinary hFB m
        rw [KOrderedTree.cpHierDef_patterns, Finset.mem_insert, KOrderedTree.mem_cpPatternsUpTo]
        simp only [FOMFormula.realize_ex, FOMFormula.realize_and,
          realize_contractRoundsEqFOM TC hFBC, FOMFormula.realize_lt,
          realize_isContractionPatternAtFOM, Option.elim_some, Option.elim_none,
          Fin.lt_def, reduceCtorEq, false_or, ↓reduceIte, show (1 : Fin 2) ≠ 0 by decide]
        constructor
        · rintro ⟨r, hr, k', hklt, hpat⟩
          exact ⟨k'.val, hr ▸ hklt, hpat⟩
        · rintro ⟨k', hklt, hpat⟩
          have hcr_lt := TC.contractRounds_lt hFBC
          exact ⟨⟨TC.contractRounds, hcr_lt⟩, rfl, ⟨k', lt_trans hklt hcr_lt⟩, hklt, hpat⟩
      constructor
      · rintro ⟨hx0, hx1, hrel⟩
        obtain ⟨i, hi⟩ := T.exists_inducedEmb_eq (T.critLeaves m) hx0
        obtain ⟨j, hj⟩ := T.exists_inducedEmb_eq (T.critLeaves m) hx1
        have harg : (env ∘ fun p : (Fin 2 × Fin 1) × Fin 1 => (p.1.1, p.2)) =
            fun p : (Fin 2 × Fin 1) × Fin 1 =>
              T.inducedEmb (T.critLeaves m) (if p.1.1 = 0 then i else j) := by
          funext ⟨⟨a, _⟩, c⟩
          rw [Subsingleton.elim c 0]
          have ha : a = 0 ∨ a = 1 := by fin_cases a <;> simp
          rcases ha with rfl | rfl
          · simp only [Function.comp_apply, ↓reduceIte]; exact (hux 0).trans hi.symm
          · simp only [Function.comp_apply, show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte]
            exact (hux 1).trans hj.symm
        rw [harg] at hrel
        have hmem := (hcp_rel i j).mp hrel
        exact KOrderedTree.mem_cpCritPatterns.mpr
          ⟨.context i j, hmem, by
            simp only [KOrderedTree.liftCritPat_context]
            exact congrArg₂ Pattern.context hi hj⟩
      · intro hcp
        obtain ⟨pC, hpC, heq⟩ := KOrderedTree.mem_cpCritPatterns.mp hcp
        cases pC with
        | subtree _ => simp [KOrderedTree.liftCritPat_subtree] at heq
        | context i j =>
            injection heq with hi hj
            refine ⟨hi ▸ T.inducedEmb_mem (T.critLeaves m) i,
              hj ▸ T.inducedEmb_mem (T.critLeaves m) j, ?_⟩
            have harg : (env ∘ fun p : (Fin 2 × Fin 1) × Fin 1 => (p.1.1, p.2)) =
                fun p : (Fin 2 × Fin 1) × Fin 1 =>
                  T.inducedEmb (T.critLeaves m) (if p.1.1 = 0 then i else j) := by
              funext ⟨⟨a, _⟩, c⟩
              rw [Subsingleton.elim c 0]
              have ha : a = 0 ∨ a = 1 := by fin_cases a <;> simp
              rcases ha with rfl | rfl
              · simp only [Function.comp_apply, ↓reduceIte]; exact (hux 0).trans hi.symm
              · simp only [Function.comp_apply, show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte]
                exact (hux 1).trans hj.symm
            rw [harg]
            exact (hcp_rel i j).mpr hpC

/-- **Proposition 4.4 (`prop-n/log n`)**: For every finite label alphabet `A`, there is an
FOM-computable function mapping every full binary tree `T` of size `n` to a hierarchical
definition `(T, P)` of constant width (`≤ 15`), depth `O(log n)` (`≤ 3 ⌊log₂ n⌋ + 4`), and
`O(n / log n)` inequivalent patterns (`≤ C_A · (n / max 1 ⌊log₂ n⌋)`). -/
theorem smallHierDef_binary_fomComputable (A : Type*) [Fintype A] :
    FOMComputableOn
      (fun M : OrderedStruct (treeAncLanguage 2 A) =>
        ∃ (T : KOrderedTree 2 A M.size) (_hFB : T.IsFullBinary), M = T.toAncOrderedStruct)
      (fun _M hM =>
        let T := Classical.choose hM
        let hFB := Classical.choose (Classical.choose_spec hM)
        (T.smallHierDef hFB (KOrderedTree.critParam_pos A _M.size)).toOrderedStruct) ∧
    (∃ C : ℕ, ∀ {n : ℕ} (T : KOrderedTree 2 A n) (hFB : T.IsFullBinary),
      let P := T.smallHierDef hFB (KOrderedTree.critParam_pos A n)
      P.depth ≤ 3 * Nat.log 2 n + 4 ∧
      P.width ≤ 15 ∧
      P.inequivCount ≤ C * (n / max 1 (Nat.log 2 n))) := by
  refine ⟨FOMComputableOn.of_interp (smallHierDefInterp A)
    (fun M hM => by
      have hMeq := Classical.choose_spec (Classical.choose_spec hM)
      rw [hMeq]
      exact (smallHierDefInterp_map (Classical.choose hM)
        (Classical.choose (Classical.choose_spec hM))).1)
    (fun M hM => by
      have hMeq := Classical.choose_spec (Classical.choose_spec hM)
      obtain ⟨hpos', hmap'⟩ :=
        smallHierDefInterp_map _ (Classical.choose (Classical.choose_spec hM))
      have hcast : ∀ {M₁ M₂ : OrderedStruct (treeAncLanguage 2 A)} (h : M₁ = M₂)
          (h1 : 0 < (smallHierDefInterp A).card M₁) (h2 : 0 < (smallHierDefInterp A).card M₂),
          (smallHierDefInterp A).mapOfPos M₁ h1 = (smallHierDefInterp A).mapOfPos M₂ h2 := by
        rintro _ _ rfl _ _; rfl
      exact (hcast hMeq _ hpos').trans hmap'),
    36 * KOrderedTree.patCodeBits A + 16, fun T hFB => T.smallHierDef_bounds hFB⟩

end Papers.arxiv_1704_08705
