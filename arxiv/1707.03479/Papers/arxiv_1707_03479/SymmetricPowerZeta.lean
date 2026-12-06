module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jonathan A. Huang, "A MacDonald formula for
   zeta functions of varieties over finite fields", arXiv:1707.03479v2,
   https://arxiv.org/abs/1707.03479. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1707_03479.LambdaWitt

import Mathlib.Data.Nat.Choose.Basic

/-!
# Section 1 & Section 3: Effective Zero-Cycles, Lemma 3.3, and Theorem 1.1 / 3.2 (MacDonald Formula)

This module formalizes Section 1 (`intro.tex`, Theorem 1.1) and the second half of Section 3
(`finitefieldcase.tex`, lines 40–103, Theorem 3.2 and Lemma 3.3) of Jonathan A. Huang,
*A MacDonald Formula for Zeta Functions of Varieties Over Finite Fields* (`arXiv:1707.03479v2`),
inside `namespace Papers.arxiv_1707_03479`. All main results (including
`symPowerWittSeriesOfFamily_eq_oppositeSeries` and
`symPowerWittSeriesOfFamily_map_complex_eq_sum_double_teichmuller` for arbitrary separated
finite-type schemes) are proved under standard Lean axioms; the smooth-proper Deligne purity
refinement `symPowerWittSeriesOfFamily_map_complex_eq_sum_double_teichmuller_of_smoothProper` uses
the external theorem axiom `AlgebraicGeometry.deligne_weil_theorem`.

1. **Effective zero-cycles and generating series (`finitefieldcase.tex`, Eq. (7))**:
   - `EffectiveZeroCycle a n`: effective zero-cycles $\sum_{x \in |X|} c_x [x]$ of degree
     $\sum_{x} c_x \deg(x) = n$ on a finite-type $F$-scheme $a : X \to \mathrm{Spec}\,F$.
   - `natCard_effectiveZeroCycle_eq_coeff_hasseWeilZeta` and
     `coeff_hasseWeilWittVector_eq_natCard_effectiveZeroCycle`: proof that
     $Z(X, t) = \sum_{n \ge 0} \#\mathrm{Eff}_n(X) t^n$, realizing Eq. (7).
2. **Symmetric-power families and Lemma 3.3 (`finitefieldcase.tex`, Eq. (6))**:
   - `IsSymmetricPowerFamily a sym symHom`: predicate characterizing a family of finite-type
     $F$-schemes $\mathrm{Sym}^n X$ whose $\mathbb{F}_{q^r}$-rational points parametrize
     degree-$n$ effective zero-cycles on $X_{\mathbb{F}_{q^r}}$, with concrete canonical witnesses
     `isSymmetricPowerFamily_base` ($\mathrm{Sym}^n(\mathrm{Spec}\,F) = \mathrm{Spec}\,F$) and
     `isSymmetricPowerFamily_empty` ($\mathrm{Sym}^0(\varnothing) = \mathrm{Spec}\,F$,
     $\mathrm{Sym}^{n+1}(\varnothing) = \varnothing$) in this module, plus
     `isSymmetricPowerFamily_affineLine` ($\mathrm{Sym}^n \mathbb{A}^1_F = \mathbb{A}^n_F$) and
     `isSymmetricPowerFamily_projectiveLine` ($\mathrm{Sym}^n \mathbb{P}^1_F = \mathbb{P}^n_F$) in
     `Examples.lean`.
   - `extensionPointCount_symPower_eq_coeff_frobenius` and
     `extensionPointCount_symPower_eq_newtonPhi` (Lemma 3.3):
     $N_r(\mathrm{Sym}^n X) = \phi(N_r(X), N_{2r}(X), \dots, N_{nr}(X))$.
3. **Theorem 1.1 & Theorem 3.2 (`intro.tex` & `finitefieldcase.tex`, Eq. (5))**:
   - `symPowerWittSeriesOfFamily_eq_oppositeSeries`: the integral Big Witt identity
     $\sum_{n \ge 0} Z_W(\mathrm{Sym}^n X) u^n =
       \boldsymbol{\sigma}_u(Z_W(X)) \in W(W(\mathbb{Z}))$.
   - `symPowerWittSeriesOfFamily_map_complex_eq_sum_double_teichmuller`: for any separated,
     quasi-compact, locally finite-type $F$-scheme (covering all quasi-projective varieties over
     $F$), the double-Teichmüller formula
     $\sum_{n \ge 0} Z_W(\mathrm{Sym}^n X) u^n =
       \sum_{i \in \{0, 1\}} (-1)^i \sum_{\alpha \in \alpha_i} [[\;[\alpha]\;]]
       \in W(W(\mathbb{C}))$,
     proved under standard Lean axioms via Dwork rationality.
   - `symPowerWittSeriesOfFamily_map_complex_eq_sum_double_teichmuller_of_smoothProper`:
     smooth-proper Deligne purity refinement with pure weights $|\alpha| = q^{i/2}$ (via
     `AlgebraicGeometry.deligne_weil_theorem`).
-/

@[expose] public section

open CategoryTheory Limits AlgebraicGeometry PaperLib
open scoped Polynomial PowerSeries

namespace Papers.arxiv_1707_03479

section EffectiveZeroCycles

universe u

variable {F : Type u} [Field F] {X : Scheme.{u}}

/-- An effective zero-cycle of degree `n` on an `F`-scheme `a : X ⟶ Spec (.of F)`: a finitely
supported multiplicity function `coeff : closedPoints X →₀ ℕ` with
`∑ x ∈ coeff.support, coeff x * a.residueDegree x.1 = n` (`finitefieldcase.tex`, line 68). -/
@[ext]
structure EffectiveZeroCycle (a : X ⟶ Spec (.of F)) (n : ℕ) where
  /-- Multiplicity of each closed point $x \in |X|$. -/
  coeff : closedPoints X →₀ ℕ
  /-- Total degree $\sum_{x \in |X|} c_x \deg(x) = n$. -/
  degree_eq : ∑ x ∈ coeff.support, coeff x * a.residueDegree x.1 = n

/-- The unique effective zero-cycle of degree `0`. -/
def effectiveZeroCycleZero (a : X ⟶ Spec (.of F)) : EffectiveZeroCycle a 0 where
  coeff := 0
  degree_eq := by simp

/-- Over a locally finite-type `F`-scheme, any two effective zero-cycles of degree `0` are equal.
-/
theorem subsingleton_effectiveZeroCycle_zero (a : X ⟶ Spec (.of F))
    [LocallyOfFiniteType a] : Subsingleton (EffectiveZeroCycle a 0) where
  allEq c₁ c₂ := by
    have hzero : ∀ c : EffectiveZeroCycle a 0, c.coeff = 0 := by
      intro c
      ext x
      by_contra hx
      have hmem : x ∈ c.coeff.support := Finsupp.mem_support_iff.mpr hx
      have hle : c.coeff x * a.residueDegree x.1 ≤
          ∑ y ∈ c.coeff.support, c.coeff y * a.residueDegree y.1 :=
        Finset.single_le_sum (f := fun y : closedPoints X ↦ c.coeff y * a.residueDegree y.1)
          (fun _ _ ↦ Nat.zero_le _) hmem
      have hdeg := c.degree_eq
      have hc1 : 1 ≤ c.coeff x := Nat.pos_of_ne_zero hx
      have hd1 : 1 ≤ a.residueDegree x.1 := a.residueDegree_pos_of_mem_closedPoints x.2
      have hprod : 1 ≤ c.coeff x * a.residueDegree x.1 := Nat.mul_pos hc1 hd1
      omega
    exact EffectiveZeroCycle.ext ((hzero c₁).trans (hzero c₂).symm)

/-- At degree `0`, there is exactly `1` effective zero-cycle. -/
@[simp]
theorem natCard_effectiveZeroCycle_zero (a : X ⟶ Spec (.of F)) [LocallyOfFiniteType a] :
    Nat.card (EffectiveZeroCycle a 0) = 1 := by
  let _ : Unique (EffectiveZeroCycle a 0) :=
    { default := effectiveZeroCycleZero a
      uniq := fun c ↦ (subsingleton_effectiveZeroCycle_zero a).allEq c (effectiveZeroCycleZero a) }
  exact Nat.card_unique

variable [Finite F]

/-- For any finite-type `F`-scheme `a : X ⟶ Spec (.of F)` and `n : ℕ`, the type
`EffectiveZeroCycle a n` is finite. -/
theorem finite_effectiveZeroCycle (a : X ⟶ Spec (.of F))
    [LocallyOfFiniteType a] [QuasiCompact a] (n : ℕ) :
    Finite (EffectiveZeroCycle a n) := by
  classical
  let S : Finset X :=
    (Finset.Icc 1 n).biUnion fun m ↦
      if hm : 0 < m then (a.closedPoints_residueDegree_dvd_finite hm).toFinset else ∅
  have hbound : ∀ (c : EffectiveZeroCycle a n) (x : closedPoints X),
      c.coeff x ≠ 0 → x.1 ∈ S ∧ c.coeff x ≤ n := by
    intro c x hx
    have hmem : x ∈ c.coeff.support := Finsupp.mem_support_iff.mpr hx
    have hdeg := c.degree_eq
    have hle : c.coeff x * a.residueDegree x.1 ≤ n := by
      have h1 : c.coeff x * a.residueDegree x.1 ≤
          ∑ y ∈ c.coeff.support, c.coeff y * a.residueDegree y.1 :=
        Finset.single_le_sum (f := fun y : closedPoints X ↦ c.coeff y * a.residueDegree y.1)
          (fun _ _ ↦ Nat.zero_le _) hmem
      omega
    have hc1 : 1 ≤ c.coeff x := Nat.pos_of_ne_zero hx
    have hd1 : 1 ≤ a.residueDegree x.1 := a.residueDegree_pos_of_mem_closedPoints x.2
    have hdeg_le : a.residueDegree x.1 ≤ n := by nlinarith
    have hcle : c.coeff x ≤ n := by nlinarith
    refine ⟨Finset.mem_biUnion.mpr ⟨a.residueDegree x.1, Finset.mem_Icc.mpr ⟨hd1, hdeg_le⟩, ?_⟩,
      hcle⟩
    split_ifs
    · exact (Set.Finite.mem_toFinset _).mpr ⟨x.2, dvd_refl _⟩
    · omega
  let encode : EffectiveZeroCycle a n → (S → Fin (n + 1)) := fun c s ↦
    ⟨min (if hs : s.1 ∈ closedPoints X then c.coeff ⟨s.1, hs⟩ else 0) n,
      Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩
  refine Finite.of_injective encode ?_
  intro c₁ c₂ heq
  ext x
  by_cases h1 : c₁.coeff x = 0
  · by_cases h2 : c₂.coeff x = 0
    · rw [h1, h2]
    · obtain ⟨hxS, hc2⟩ := hbound c₂ x h2
      have hs := congrArg Fin.val (congrFun heq ⟨x.1, hxS⟩)
      dsimp only [encode] at hs
      simp only [x.2, ↓reduceDIte, h1, Nat.zero_min, Nat.min_eq_left hc2] at hs
      exact h1.trans hs
  · obtain ⟨hxS, hc1⟩ := hbound c₁ x h1
    have hs := congrArg Fin.val (congrFun heq ⟨x.1, hxS⟩)
    dsimp only [encode] at hs
    simp only [x.2, ↓reduceDIte, Nat.min_eq_left hc1] at hs
    by_cases h2 : c₂.coeff x = 0
    · simp only [h2, Nat.zero_min] at hs
      exact hs.trans h2.symm
    · obtain ⟨_, hc2⟩ := hbound c₂ x h2
      simp only [Nat.min_eq_left hc2] at hs
      exact hs

private abbrev SupportedCycle (a : X ⟶ Spec (.of F))
    (S : Finset (closedPoints X)) (n : ℕ) : Type u :=
  {c : closedPoints X → ℕ //
    (∀ x : closedPoints X, c x ≠ 0 → x ∈ S) ∧
    ∑ x ∈ S, c x * a.residueDegree x.1 = n}

omit [Finite F] in
private lemma sigma_supportedCycle_ext (a : X ⟶ Spec (.of F))
    {T : Finset (closedPoints X)} {n d : ℕ}
    {q₁ q₂ : Fin (n / d + 1)} (hq : q₁ = q₂)
    {c₁ : SupportedCycle a T (n - q₁.1 * d)}
    {c₂ : SupportedCycle a T (n - q₂.1 * d)}
    (hc : c₁.1 = c₂.1) :
    (⟨q₁, c₁⟩ : Σ q : Fin (n / d + 1), SupportedCycle a T (n - q.1 * d)) = ⟨q₂, c₂⟩ := by
  subst hq
  exact congrArg (Sigma.mk q₁) (Subtype.ext hc)

omit [Finite F] in
private theorem coeff_prod_eulerFactor_eq_natCard (a : X ⟶ Spec (.of F))
    [LocallyOfFiniteType a] (S : Finset (closedPoints X)) (n : ℕ) :
    PowerSeries.coeff n (∏ x ∈ S, PowerSeries.eulerFactor ℤ (a.residueDegree x.1)) =
      (Nat.card (SupportedCycle a S n) : ℤ) := by
  classical
  induction S using Finset.induction generalizing n with
  | empty =>
    rw [Finset.prod_empty, PowerSeries.coeff_one]
    by_cases hn : n = 0
    · subst hn
      simp only [↓reduceIte]
      let _ : Unique (SupportedCycle a ∅ 0) :=
        { default := ⟨fun _ ↦ 0, by simp, by simp⟩
          uniq := fun ⟨c, hsupp, _⟩ ↦ Subtype.ext <| funext fun x ↦ by
            by_contra hx
            exact Finset.notMem_empty x (hsupp x hx) }
      rw [Nat.card_unique, Nat.cast_one]
    · simp only [hn, ↓reduceIte]
      have hemp : IsEmpty (SupportedCycle a ∅ n) :=
        ⟨fun ⟨_, _, hc⟩ ↦ hn (by simpa using hc.symm)⟩
      rw [@Nat.card_of_isEmpty _ hemp, Nat.cast_zero]
  | @insert s T hs ih =>
    let d := a.residueDegree s.1
    have hd : 0 < d := a.residueDegree_pos_of_mem_closedPoints s.2
    rw [Finset.prod_insert hs, PowerSeries.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun i j ↦ PowerSeries.coeff i (PowerSeries.eulerFactor ℤ d) *
          PowerSeries.coeff j
            (∏ x ∈ T, PowerSeries.eulerFactor ℤ (a.residueDegree x.1))) n]
    have hsum1 :
        ∑ k ∈ Finset.range (n + 1),
          PowerSeries.coeff k (PowerSeries.eulerFactor ℤ d) *
            PowerSeries.coeff (n - k)
              (∏ x ∈ T, PowerSeries.eulerFactor ℤ (a.residueDegree x.1)) =
        ∑ q : Fin (n / d + 1),
          (Nat.card (SupportedCycle a T (n - q.1 * d)) : ℤ) := by
      have hfilt :
          ∑ k ∈ Finset.range (n + 1),
            PowerSeries.coeff k (PowerSeries.eulerFactor ℤ d) *
              PowerSeries.coeff (n - k)
                (∏ x ∈ T, PowerSeries.eulerFactor ℤ (a.residueDegree x.1)) =
          ∑ k ∈ (Finset.range (n + 1)).filter (fun k ↦ d ∣ k),
            PowerSeries.coeff (n - k)
              (∏ x ∈ T, PowerSeries.eulerFactor ℤ (a.residueDegree x.1)) := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [PowerSeries.coeff_eulerFactor]
        split_ifs <;> simp
      rw [hfilt]
      refine (Finset.sum_bij (s := Finset.univ)
        (t := (Finset.range (n + 1)).filter (fun k ↦ d ∣ k))
        (fun (q : Fin (n / d + 1)) _ ↦ q.1 * d)
        (fun q _ ↦ ?_) (fun q₁ _ q₂ _ h ↦ Fin.ext (mul_right_cancel₀ hd.ne' h))
        (fun k hk ↦ ?_) (fun q _ ↦ (ih (n - q.1 * d)).symm)).symm
      · rw [Finset.mem_filter, Finset.mem_range]
        have hqle : q.1 ≤ n / d := Nat.le_of_lt_succ q.2
        have hmul_le : q.1 * d ≤ n := (Nat.le_div_iff_mul_le hd).mp hqle
        exact ⟨Nat.lt_succ_of_le hmul_le, dvd_mul_left d q.1⟩
      · rw [Finset.mem_filter, Finset.mem_range] at hk
        obtain ⟨k_le, ⟨m, rfl⟩⟩ := hk
        have hm_le : m ≤ n / d := (Nat.le_div_iff_mul_le hd).mpr (by rw [mul_comm]; omega)
        exact ⟨⟨m, Nat.lt_succ_of_le hm_le⟩, Finset.mem_univ _, mul_comm m d⟩
    rw [hsum1]
    have hfin_fib : ∀ q : Fin (n / d + 1), Finite (SupportedCycle a T (n - q.1 * d)) := by
      intro q
      let emb : SupportedCycle a T (n - q.1 * d) → (T → Fin (n + 1)) := fun c' x ↦
        ⟨min (c'.1 x.1) n, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩
      refine Finite.of_injective emb fun c₁ c₂ h ↦ Subtype.ext <| funext fun x ↦ ?_
      by_cases hxT : x ∈ T
      · have hx_pos : 1 ≤ a.residueDegree x.1 := a.residueDegree_pos_of_mem_closedPoints x.2
        have hsum1' := c₁.2.2
        have hsum2' := c₂.2.2
        have hle1 : c₁.1 x * a.residueDegree x.1 ≤ ∑ y ∈ T, c₁.1 y * a.residueDegree y.1 :=
          Finset.single_le_sum
            (f := fun y : closedPoints X ↦ c₁.1 y * a.residueDegree y.1)
            (fun _ _ ↦ Nat.zero_le _) hxT
        have hle2 : c₂.1 x * a.residueDegree x.1 ≤ ∑ y ∈ T, c₂.1 y * a.residueDegree y.1 :=
          Finset.single_le_sum
            (f := fun y : closedPoints X ↦ c₂.1 y * a.residueDegree y.1)
            (fun _ _ ↦ Nat.zero_le _) hxT
        have h1' : c₁.1 x * 1 ≤ c₁.1 x * a.residueDegree x.1 := Nat.mul_le_mul_left _ hx_pos
        have h2' : c₂.1 x * 1 ≤ c₂.1 x * a.residueDegree x.1 := Nat.mul_le_mul_left _ hx_pos
        have hc1 : c₁.1 x ≤ n := by omega
        have hc2 : c₂.1 x ≤ n := by omega
        have hv := congrArg Fin.val (congrFun h ⟨x, hxT⟩)
        dsimp only [emb] at hv
        rwa [Nat.min_eq_left hc1, Nat.min_eq_left hc2] at hv
      · have h10 : c₁.1 x = 0 := by by_contra hne; exact hxT (c₁.2.1 x hne)
        have h20 : c₂.1 x = 0 := by by_contra hne; exact hxT (c₂.2.1 x hne)
        rw [h10, h20]
    let heq :
        SupportedCycle a (insert s T) n ≃
        Σ q : Fin (n / d + 1), SupportedCycle a T (n - q.1 * d) :=
      { toFun := fun c ↦
          have hsum_ins : c.1 s * d + ∑ x ∈ T, c.1 x * a.residueDegree x.1 = n := by
            have h1 := c.2.2
            rwa [Finset.sum_insert hs] at h1
          have hqs : c.1 s * d ≤ n := by omega
          have hq_lt : c.1 s < n / d + 1 :=
            Nat.lt_succ_of_le ((Nat.le_div_iff_mul_le hd).mpr hqs)
          ⟨⟨c.1 s, hq_lt⟩,
            ⟨Function.update c.1 s 0,
              fun x hx ↦ by
                by_cases hxs : x = s
                · subst hxs; simp at hx
                · rw [Function.update_of_ne hxs] at hx
                  exact (Finset.mem_insert.mp (c.2.1 x hx)).resolve_left hxs,
              by
                have hT :
                    ∑ x ∈ T, Function.update c.1 s 0 x * a.residueDegree x.1 =
                      ∑ x ∈ T, c.1 x * a.residueDegree x.1 := by
                  refine Finset.sum_congr rfl fun x hx ↦ ?_
                  have hne : x ≠ s := fun hxs ↦ hs (hxs ▸ hx)
                  rw [Function.update_of_ne hne]
                dsimp only
                rw [hT]
                omega⟩⟩
        invFun := fun ⟨q, c'⟩ ↦
          ⟨Function.update c'.1 s q.1,
            fun x hx ↦ by
              by_cases hxs : x = s
              · subst hxs; exact Finset.mem_insert_self x T
              · rw [Function.update_of_ne hxs] at hx
                exact Finset.mem_insert_of_mem (c'.2.1 x hx),
            by
              rw [Finset.sum_insert hs, Function.update_self]
              have hT :
                  ∑ x ∈ T, Function.update c'.1 s q.1 x * a.residueDegree x.1 =
                    ∑ x ∈ T, c'.1 x * a.residueDegree x.1 := by
                refine Finset.sum_congr rfl fun x hx ↦ ?_
                have hne : x ≠ s := fun hxs ↦ hs (hxs ▸ hx)
                rw [Function.update_of_ne hne]
              have hqle : q.1 * d ≤ n :=
                (Nat.le_div_iff_mul_le hd).mp (Nat.le_of_lt_succ q.2)
              rw [hT, c'.2.2]
              dsimp only [d] at hqle ⊢
              omega⟩
        left_inv := fun c ↦ Subtype.ext <| funext fun x ↦ by
          by_cases hxs : x = s
          · subst hxs; simp
          · simp [hxs]
        right_inv := fun ⟨q, c'⟩ ↦ by
          refine sigma_supportedCycle_ext a (Fin.ext (by simp)) (funext fun x ↦ ?_)
          by_cases hxs : x = s
          · subst hxs
            simp only [Function.update_self]
            by_contra hne
            exact hs (c'.2.1 x (Ne.symm hne))
          · simp [hxs] }
    rw [Nat.card_congr heq, Nat.card_sigma, Nat.cast_sum]

private theorem ghostComponent_eq_of_logOf_eq_mk' (P : BigWittVector ℚ) (c : ℕ → ℚ)
    (hlog : PowerSeries.logOf P.series = PowerSeries.mk fun m ↦ (m : ℚ)⁻¹ • c m)
    {k : ℕ} (hk : 1 ≤ k) :
    P.ghostComponent k = c k := by
  have hdiff := (PowerSeries.logOf_eq_mk_iff P.constantCoeff_series c).mp hlog
  have hmulX := congrArg (fun f : ℚ⟦X⟧ ↦ PowerSeries.X * f) hdiff
  rw [← mul_assoc, ← BigWittVector.series_mul_ghostSeries P, mul_comm _ P.series] at hmulX
  have hu : IsUnit P.series :=
    PowerSeries.isUnit_iff_constantCoeff.mpr (by rw [P.constantCoeff_series]; exact isUnit_one)
  have hgs : P.ghostSeries = PowerSeries.X * PowerSeries.mk fun m ↦ c (m + 1) :=
    hu.mul_left_cancel hmulX.symm
  rcases k with _ | m
  · omega
  · rw [BigWittVector.ghostComponent_def, hgs, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_mk]

/-- **Generating series of effective zero-cycles (`finitefieldcase.tex`, Eq. (7))**:
for any finite-type $F$-scheme $a : X \to \mathrm{Spec}\,F$,
$[t^n] Z(X, t) = \#\mathrm{Eff}_n(X)$ for every $n \in \mathbb{N}$. -/
theorem natCard_effectiveZeroCycle_eq_coeff_hasseWeilZeta
    (a : X ⟶ Spec (.of F)) [LocallyOfFiniteType a] [QuasiCompact a] (n : ℕ) :
    (Nat.card (EffectiveZeroCycle a n) : ℚ) = PowerSeries.coeff n a.hasseWeilZeta := by
  classical
  let S : Finset X :=
    (Finset.Icc 1 n).biUnion fun m ↦
      if hm : 0 < m then (a.closedPoints_residueDegree_dvd_finite hm).toFinset else ∅
  have hS_closed : ∀ x ∈ S, x ∈ closedPoints X := by
    intro x hx
    rcases Finset.mem_biUnion.mp hx with ⟨m, _, hxm⟩
    split_ifs at hxm with hm
    · exact ((Set.Finite.mem_toFinset _).mp hxm).1
    · simp at hxm
  have hS_pos : ∀ x ∈ S, 0 < a.residueDegree x := fun x hx ↦
    a.residueDegree_pos_of_mem_closedPoints (hS_closed x hx)
  let PZ : ℤ⟦X⟧ := ∏ x ∈ S, PowerSeries.eulerFactor ℤ (a.residueDegree x)
  let PQ : ℚ⟦X⟧ := ∏ x ∈ S, PowerSeries.eulerFactor ℚ (a.residueDegree x)
  have hPQ_map : PQ = PZ.map (Int.castRingHom ℚ) := by
    dsimp only [PQ, PZ]
    rw [map_prod]
    refine Finset.prod_congr rfl fun x _ ↦ ?_
    ext k
    rw [PowerSeries.coeff_map, PowerSeries.coeff_eulerFactor, PowerSeries.coeff_eulerFactor]
    split_ifs <;> simp
  have hPQ_const : PowerSeries.constantCoeff PQ = 1 := by
    rw [map_prod]
    exact Finset.prod_eq_one fun x _ ↦ PowerSeries.constantCoeff_eulerFactor ℚ _
  let WZ : BigWittVector ℚ := ⟨a.hasseWeilZeta, a.constantCoeff_hasseWeilZeta⟩
  let WP : BigWittVector ℚ := ⟨PQ, hPQ_const⟩
  have hghost : ∀ k : ℕ, 1 ≤ k → k ≤ n → WZ.ghostComponent k = WP.ghostComponent k := by
    intro k hk1 hkn
    have hk_pos : 0 < k := by omega
    have hWZ_k : WZ.ghostComponent k = (a.extensionPointCount k : ℚ) := by
      refine ghostComponent_eq_of_logOf_eq_mk' WZ (fun m ↦ (a.extensionPointCount m : ℚ)) ?_ hk1
      simp [WZ, smul_eq_mul]
    have hPQ_seq :
        PQ =
          PowerSeries.seqZeta
            (fun m ↦ ∑ x ∈ S with a.residueDegree x ∣ m, (a.residueDegree x : ℚ)) :=
      PowerSeries.prod_eulerFactor_eq_seqZeta S (fun x ↦ a.residueDegree x) hS_pos
    have hWP_k :
        WP.ghostComponent k = ∑ x ∈ S with a.residueDegree x ∣ k, (a.residueDegree x : ℚ) := by
      refine ghostComponent_eq_of_logOf_eq_mk' WP
        (fun m ↦ ∑ x ∈ S with a.residueDegree x ∣ m, (a.residueDegree x : ℚ)) ?_ hk1
      change PowerSeries.logOf PQ = _
      rw [hPQ_seq, PowerSeries.logOf_seqZeta]
    rw [hWZ_k, hWP_k]
    let ht := a.closedPoints_residueDegree_dvd_finite hk_pos
    rw [a.extensionPointCount_eq_sum_closedPoints hk_pos ht, Nat.cast_sum]
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext x
    simp only [Finset.mem_filter, Set.Finite.mem_toFinset]
    refine ⟨fun hx ↦ ⟨?_, hx.2⟩, fun hx ↦ ⟨hS_closed x hx.1, hx.2⟩⟩
    refine Finset.mem_biUnion.mpr ⟨k, Finset.mem_Icc.mpr ⟨hk1, hkn⟩, ?_⟩
    split_ifs
    exact (Set.Finite.mem_toFinset ht).mpr hx
  have hzeta_eq_PZ : PowerSeries.coeff n a.hasseWeilZeta = ((PowerSeries.coeff n PZ : ℤ) : ℚ) := by
    have hcoeff_eq := BigWittVector.coeff_eq_of_ghostComponent_eq_le hghost n le_rfl
    have hq : PowerSeries.coeff n PQ = ((PowerSeries.coeff n PZ : ℤ) : ℚ) := by
      rw [hPQ_map, PowerSeries.coeff_map, eq_intCast]
    rw [← hq]
    exact (BigWittVector.coeff_def n WZ).symm.trans
      (hcoeff_eq.trans (BigWittVector.coeff_def n WP))
  let Scp : Finset (closedPoints X) := S.attach.map
    ⟨fun (s : S) ↦ (⟨s.1, hS_closed s.1 s.2⟩ : closedPoints X),
      fun _ _ h ↦ Subtype.ext (congrArg (Subtype.val : closedPoints X → X) h)⟩
  have hPZ_Scp :
      PZ = ∏ x ∈ Scp, PowerSeries.eulerFactor ℤ (a.residueDegree x.1) := by
    dsimp only [PZ, Scp]
    rw [Finset.prod_map]
    exact (Finset.prod_attach S fun x ↦ PowerSeries.eulerFactor ℤ (a.residueDegree x)).symm
  have hPZ_card := coeff_prod_eulerFactor_eq_natCard a Scp n
  rw [← hPZ_Scp] at hPZ_card
  have hsupp_in_Scp : ∀ (c : EffectiveZeroCycle a n) (x : closedPoints X),
      c.coeff x ≠ 0 → x ∈ Scp := by
    intro c x hx
    have hmem : x ∈ c.coeff.support := Finsupp.mem_support_iff.mpr hx
    have hdeg := c.degree_eq
    have hle : c.coeff x * a.residueDegree x.1 ≤ n := by
      have h1 : c.coeff x * a.residueDegree x.1 ≤
          ∑ y ∈ c.coeff.support, c.coeff y * a.residueDegree y.1 :=
        Finset.single_le_sum (f := fun y : closedPoints X ↦ c.coeff y * a.residueDegree y.1)
          (fun _ _ ↦ Nat.zero_le _) hmem
      omega
    have hc1 : 1 ≤ c.coeff x := Nat.pos_of_ne_zero hx
    have hd1 : 1 ≤ a.residueDegree x.1 := a.residueDegree_pos_of_mem_closedPoints x.2
    have hdeg_le : a.residueDegree x.1 ≤ n := by nlinarith
    have hxS : x.1 ∈ S := by
      refine Finset.mem_biUnion.mpr ⟨a.residueDegree x.1, Finset.mem_Icc.mpr ⟨hd1, hdeg_le⟩, ?_⟩
      split_ifs
      · exact (Set.Finite.mem_toFinset _).mpr ⟨x.2, dvd_refl _⟩
      · omega
    exact Finset.mem_map.mpr ⟨(⟨x.1, hxS⟩ : S), Finset.mem_attach S _, Subtype.ext rfl⟩
  let heq : EffectiveZeroCycle a n ≃ SupportedCycle a Scp n :=
    { toFun := fun c ↦
        ⟨c.coeff, hsupp_in_Scp c, by
          have hsub : c.coeff.support ⊆ Scp := fun x hx ↦
            hsupp_in_Scp c x (Finsupp.mem_support_iff.mp hx)
          exact (Finset.sum_subset hsub fun x _ hx_not ↦ by
            rw [Finsupp.notMem_support_iff.mp hx_not, zero_mul]).symm.trans c.degree_eq⟩
      invFun := fun c ↦
        { coeff := Finsupp.onFinset Scp c.1 c.2.1
          degree_eq := by
            have hsub : (Finsupp.onFinset Scp c.1 c.2.1).support ⊆ Scp :=
              Finsupp.support_onFinset_subset
            rw [Finset.sum_subset hsub]
            · simp only [Finsupp.onFinset_apply]
              exact c.2.2
            · intro x _ hx_not
              rw [Finsupp.notMem_support_iff.mp hx_not, zero_mul] }
      left_inv := fun c ↦ by
        ext x
        simp [Finsupp.onFinset_apply]
      right_inv := fun c ↦ Subtype.ext <| funext fun x ↦ by
        simp [Finsupp.onFinset_apply] }
  rw [hzeta_eq_PZ, hPZ_card, Int.cast_natCast, Nat.card_congr heq]

/-- Integral form of `finitefieldcase.tex`, Eq. (7): the $n$-th coefficient of
$Z_W(a) \in W(\mathbb{Z})$ equals $\#\mathrm{Eff}_n(X) \in \mathbb{Z}$. -/
@[simp]
theorem coeff_hasseWeilWittVector_eq_natCard_effectiveZeroCycle
    (a : X ⟶ Spec (.of F)) [LocallyOfFiniteType a] [QuasiCompact a] (n : ℕ) :
    (hasseWeilWittVector a).coeff n = (Nat.card (EffectiveZeroCycle a n) : ℤ) := by
  apply Int.cast_injective (α := ℚ)
  have h1 := congrArg (PowerSeries.coeff n) (series_map_intCast_hasseWeilWittVector a)
  rw [BigWittVector.series_map, PowerSeries.coeff_map, eq_intCast, ← BigWittVector.coeff_def] at h1
  rw [h1, ← natCard_effectiveZeroCycle_eq_coeff_hasseWeilZeta a n, Int.cast_natCast]

/-- Effective zero-cycle count over a degree-$r$ base-change extension $E / F$ equals the $n$-th
coefficient of $\mathrm{Fr}_r(Z_W(a))$ (`finitefieldcase.tex`, line 76). -/
theorem natCard_effectiveZeroCycle_baseChange_eq_coeff_frobenius
    (a : X ⟶ Spec (.of F)) [LocallyOfFiniteType a] [QuasiCompact a]
    (E : Type u) [Field E] [Finite E] [Algebra F E] {r : ℕ} (hr : 1 ≤ r)
    (hdeg : Module.finrank F E = r) (n : ℕ) :
    (Nat.card (EffectiveZeroCycle
      (pullback.snd a (Spec.map (CommRingCat.ofHom (algebraMap F E)))) n) : ℤ) =
      (BigWittVector.frobenius r hr (hasseWeilWittVector a)).coeff n := by
  rw [← coeff_hasseWeilWittVector_eq_natCard_effectiveZeroCycle,
    frobenius_hasseWeilWittVector a E hr hdeg]

end EffectiveZeroCycles

/-! ### 2. Symmetric-Power Families, Lemma 3.3, and Theorem 1.1 / 3.2 -/

section SymmetricPowerMacDonald

universe u

variable {F : Type u} [Field F] [Finite F] {X : Scheme.{u}}

/-- A family of schemes `(sym n, symHom n)_{n ≥ 0}` over `Spec (.of F)` realizes the symmetric
powers $\mathrm{Sym}^n X$ of a finite-type $F$-scheme `a : X ⟶ Spec (.of F)` when each `symHom n`
is of finite type over `Spec (.of F)` and its rational points over every finite field extension
$E / F$ count degree-$n$ effective zero-cycles on $X_E$ (`finitefieldcase.tex`, line 68). -/
structure IsSymmetricPowerFamily (a : X ⟶ Spec (.of F))
    (sym : ℕ → Scheme.{u}) (symHom : ∀ n : ℕ, sym n ⟶ Spec (.of F)) : Prop where
  /-- Each $\mathrm{Sym}^n X$ is locally of finite type over $\mathrm{Spec}\,F$. -/
  locallyOfFiniteType : ∀ n : ℕ, LocallyOfFiniteType (symHom n)
  /-- Each $\mathrm{Sym}^n X$ is quasi-compact over $\mathrm{Spec}\,F$. -/
  quasiCompact : ∀ n : ℕ, QuasiCompact (symHom n)
  /-- For every finite extension $E / F$, $(\mathrm{Sym}^n X)(E)$ has cardinality equal to the
  number of degree-$n$ effective zero-cycles on $X_E$. -/
  numberOfRationalPoints_baseChange :
    ∀ (E : Type u) [Field E] [Finite E] [Algebra F E] (n : ℕ),
      (symHom n).numberOfRationalPoints E =
        Nat.card (EffectiveZeroCycle
          (pullback.snd a (Spec.map (CommRingCat.ofHom (algebraMap F E)))) n)

omit [Finite F] in
private lemma numberOfRationalPoints_id_spec (E : Type u) [Field E] [Algebra F E] :
    Scheme.Hom.numberOfRationalPoints E (𝟙 (Spec (.of F))) = 1 := by
  rw [Scheme.Hom.numberOfRationalPoints_def]
  exact Nat.card_eq_one_iff_exists.mpr
    ⟨⟨Spec.map (CommRingCat.ofHom (algebraMap F E)), by simp⟩,
      fun x ↦ Subtype.ext (by simpa using x.2)⟩

private lemma hasseWeilWittVector_id_spec :
    hasseWeilWittVector (𝟙 (Spec (.of F))) = 1 := by
  refine BigWittVector.ext_of_ghostComponent fun r hr ↦ ?_
  let _ : CharP F (ringChar F) := ringChar.charP F
  let _ : NeZero r := ⟨by omega⟩
  let E := ULift.{u} (FiniteField.Extension F (ringChar F) r)
  rw [ghostComponent_hasseWeilWittVector _ hr, BigWittVector.ghostComponent_one_right hr,
    Scheme.Hom.extensionPointCount_of_neZero _ r, numberOfRationalPoints_id_spec E, Nat.cast_one]

/-- Concrete witness for `IsSymmetricPowerFamily` on the base point $\mathrm{Spec}\,F$:
$\mathrm{Sym}^n(\mathrm{Spec}\,F) = \mathrm{Spec}\,F$ for all $n \in \mathbb{N}$. -/
theorem isSymmetricPowerFamily_base :
    IsSymmetricPowerFamily (𝟙 (Spec (.of F))) (fun _ ↦ Spec (.of F))
      (fun _ ↦ 𝟙 (Spec (.of F))) where
  locallyOfFiniteType := fun _ ↦ inferInstance
  quasiCompact := fun _ ↦ inferInstance
  numberOfRationalPoints_baseChange := fun E _ _ _ n ↦ by
    have hr : 1 ≤ Module.finrank F E := Module.finrank_pos
    refine Nat.cast_injective (R := ℤ) ?_
    rw [natCard_effectiveZeroCycle_baseChange_eq_coeff_frobenius _ E hr rfl n,
      hasseWeilWittVector_id_spec, map_one, BigWittVector.coeff_one,
      numberOfRationalPoints_id_spec E, Nat.cast_one]

omit [Finite F] in
private lemma quasiCompact_initial_to_spec : QuasiCompact (initial.to (Spec (.of F))) :=
  ⟨fun U _ _ ↦ by
    rw [Set.eq_empty_of_isEmpty (initial.to (Spec (.of F)) ⁻¹' U)]
    exact isCompact_empty⟩

omit [Finite F] in
private lemma numberOfRationalPoints_initial_to_spec (E : Type u) [Field E] [Algebra F E] :
    Scheme.Hom.numberOfRationalPoints E (initial.to (Spec (.of F))) = 0 := by
  rw [Scheme.Hom.numberOfRationalPoints_def]
  exact Nat.card_eq_zero.mpr (Or.inl ⟨fun x ↦
    (inferInstance : IsEmpty (⊥_ Scheme.{u})).false (x.1.base (⊥ : PrimeSpectrum E))⟩)

private lemma hasseWeilWittVector_initial_to_spec :
    let _ := quasiCompact_initial_to_spec (F := F)
    hasseWeilWittVector (initial.to (Spec (.of F))) = 0 := by
  let _ := quasiCompact_initial_to_spec (F := F)
  refine BigWittVector.ext_of_ghostComponent fun r hr ↦ ?_
  let _ : CharP F (ringChar F) := ringChar.charP F
  let _ : NeZero r := ⟨by omega⟩
  let E := ULift.{u} (FiniteField.Extension F (ringChar F) r)
  rw [ghostComponent_hasseWeilWittVector _ hr, ← BigWittVector.ghostAddHom_apply r, map_zero,
    Scheme.Hom.extensionPointCount_of_neZero _ r, numberOfRationalPoints_initial_to_spec E,
    Nat.cast_zero]

/-- Concrete witness for `IsSymmetricPowerFamily` on the empty scheme $\varnothing$:
$\mathrm{Sym}^0(\varnothing) = \mathrm{Spec}\,F$ and $\mathrm{Sym}^{n + 1}(\varnothing) =
\varnothing$. -/
theorem isSymmetricPowerFamily_empty :
    IsSymmetricPowerFamily (initial.to (Spec (.of F)))
      (fun n ↦ match n with | 0 => Spec (.of F) | _ + 1 => ⊥_ Scheme.{u})
      (fun n ↦ match n with | 0 => 𝟙 (Spec (.of F)) | _ + 1 => initial.to (Spec (.of F))) where
  locallyOfFiniteType := fun n ↦ by cases n <;> infer_instance
  quasiCompact := fun n ↦ by
    cases n with
    | zero => infer_instance
    | succ _ => exact quasiCompact_initial_to_spec (F := F)
  numberOfRationalPoints_baseChange := fun E _ _ _ n ↦ by
    let _ := quasiCompact_initial_to_spec (F := F)
    have hr : 1 ≤ Module.finrank F E := Module.finrank_pos
    refine Nat.cast_injective (R := ℤ) ?_
    rw [natCard_effectiveZeroCycle_baseChange_eq_coeff_frobenius _ E hr rfl n,
      hasseWeilWittVector_initial_to_spec, map_zero]
    cases n with
    | zero =>
      simp [numberOfRationalPoints_id_spec E]
    | succ m =>
      rw [numberOfRationalPoints_initial_to_spec E, Nat.cast_zero, BigWittVector.coeff_def,
        BigWittVector.series_zero, PowerSeries.coeff_one]
      simp

/-- Degree-$r$ extension point count of $\mathrm{Sym}^n X$ expressed via Witt Frobenius:
$N_r(\mathrm{Sym}^n X) = [t^n]\,\mathrm{Fr}_r(Z_W(X))$ (`finitefieldcase.tex`, line 76). -/
theorem extensionPointCount_symPower_eq_coeff_frobenius
    (a : X ⟶ Spec (.of F)) [LocallyOfFiniteType a] [QuasiCompact a]
    {sym : ℕ → Scheme.{u}} {symHom : ∀ n : ℕ, sym n ⟶ Spec (.of F)}
    (hsym : IsSymmetricPowerFamily a sym symHom)
    (n : ℕ) {r : ℕ} (hr : 1 ≤ r) :
    ((symHom n).extensionPointCount r : ℤ) =
      (BigWittVector.frobenius r hr (hasseWeilWittVector a)).coeff n := by
  let _ : CharP F (ringChar F) := ringChar.charP F
  let _ : NeZero r := ⟨by omega⟩
  let E := ULift.{u} (FiniteField.Extension F (ringChar F) r)
  have hdeg : Module.finrank F E = r := by
    rw [(ULift.algEquiv (R := F)
      (A := FiniteField.Extension F (ringChar F) r)).toLinearEquiv.finrank_eq,
      FiniteField.finrank_extension]
  rw [(symHom n).extensionPointCount_of_neZero r,
    hsym.numberOfRationalPoints_baseChange E n,
    natCard_effectiveZeroCycle_baseChange_eq_coeff_frobenius a E hr hdeg n]

/-- **Lemma 3.3 (`finitefieldcase.tex`, Eq. (6))**:
For any finite-type $F$-scheme $X$ and symmetric-power family $\mathrm{Sym}^n X$,
$N_r(\mathrm{Sym}^n X) = \phi(N_r(X), N_{2r}(X), \dots, N_{nr}(X))$ for all $n \in \mathbb{N}$
and $r \ge 1$. -/
theorem extensionPointCount_symPower_eq_newtonPhi
    (a : X ⟶ Spec (.of F)) [LocallyOfFiniteType a] [QuasiCompact a]
    {sym : ℕ → Scheme.{u}} {symHom : ∀ n : ℕ, sym n ⟶ Spec (.of F)}
    (hsym : IsSymmetricPowerFamily a sym symHom)
    (n : ℕ) {r : ℕ} (hr : 1 ≤ r) :
    ((symHom n).extensionPointCount r : ℚ) =
      newtonPhi n (fun k ↦ (a.extensionPointCount (k * r) : ℚ)) := by
  have h1 :
      ((Int.castRingHom ℚ) (((symHom n).extensionPointCount r : ℤ))) =
        (Int.castRingHom ℚ)
          ((BigWittVector.frobenius r hr (hasseWeilWittVector a)).coeff n) :=
    congrArg (Int.castRingHom ℚ)
      (extensionPointCount_symPower_eq_coeff_frobenius a hsym n hr)
  rw [eq_intCast, Int.cast_natCast,
    map_coeff_eq_newtonPhi (Int.castRingHom ℚ)] at h1
  rw [h1]
  congr 1
  ext k
  rcases k with _ | m
  · simp
  · rw [BigWittVector.ghostComponent_frobenius,
      ghostComponent_hasseWeilWittVector a (Nat.mul_pos (Nat.succ_pos m) hr),
      eq_intCast, Int.cast_natCast]

/-- The symmetric-power Hasse–Weil Witt generating series
$\sum_{n \ge 0} Z_W(\mathrm{Sym}^n X) u^n \in W(W(\mathbb{Z}))$. -/
noncomputable def symPowerWittSeriesOfFamily
    (a : X ⟶ Spec (.of F)) [LocallyOfFiniteType a]
    (sym : ℕ → Scheme.{u}) (symHom : ∀ n : ℕ, sym n ⟶ Spec (.of F))
    (hsym : IsSymmetricPowerFamily a sym symHom) :
    BigWittVector (BigWittVector ℤ) where
  series := PowerSeries.mk fun n ↦
    let _ := hsym.locallyOfFiniteType n
    let _ := hsym.quasiCompact n
    hasseWeilWittVector (symHom n)
  constantCoeff_series := by
    rw [PowerSeries.constantCoeff_mk]
    let _ := hsym.locallyOfFiniteType 0
    let _ := hsym.quasiCompact 0
    refine BigWittVector.ext_of_ghostComponent fun r hr ↦ ?_
    let _ : CharP F (ringChar F) := ringChar.charP F
    let _ : NeZero r := ⟨by omega⟩
    let E := ULift.{u} (FiniteField.Extension F (ringChar F) r)
    rw [ghostComponent_hasseWeilWittVector (symHom 0) hr,
      BigWittVector.ghostComponent_one_right hr,
      (symHom 0).extensionPointCount_of_neZero r,
      hsym.numberOfRationalPoints_baseChange E 0,
      natCard_effectiveZeroCycle_zero, Nat.cast_one]

/-- The $u^n$-coefficient of `symPowerWittSeriesOfFamily` is $Z_W(\mathrm{Sym}^n X)$. -/
@[simp]
theorem coeff_symPowerWittSeriesOfFamily
    (a : X ⟶ Spec (.of F)) [LocallyOfFiniteType a]
    {sym : ℕ → Scheme.{u}} {symHom : ∀ n : ℕ, sym n ⟶ Spec (.of F)}
    (hsym : IsSymmetricPowerFamily a sym symHom) (n : ℕ) :
    (symPowerWittSeriesOfFamily a sym symHom hsym).coeff n =
      let _ := hsym.locallyOfFiniteType n
      let _ := hsym.quasiCompact n
      hasseWeilWittVector (symHom n) := by
  rw [BigWittVector.coeff_def]
  simp [symPowerWittSeriesOfFamily]

/-- **Theorem 1.1 & Theorem 3.2 (Integral Witt Form, `finitefieldcase.tex`, §3.1)**:
For any finite-type $F$-scheme $X$,
$\sum_{n \ge 0} Z_W(\mathrm{Sym}^n X) u^n = \boldsymbol{\sigma}_u(Z_W(X)) \in W(W(\mathbb{Z}))$. -/
theorem symPowerWittSeriesOfFamily_eq_oppositeSeries
    (a : X ⟶ Spec (.of F)) [LocallyOfFiniteType a] [QuasiCompact a]
    {sym : ℕ → Scheme.{u}} {symHom : ∀ n : ℕ, sym n ⟶ Spec (.of F)}
    (hsym : IsSymmetricPowerFamily a sym symHom) :
    symPowerWittSeriesOfFamily a sym symHom hsym =
      PreLambdaRing.oppositeSeries (hasseWeilWittVector a) := by
  refine BigWittVector.ext_coeff fun n ↦ ?_
  rw [coeff_symPowerWittSeriesOfFamily a hsym n]
  let _ := hsym.locallyOfFiniteType n
  let _ := hsym.quasiCompact n
  refine BigWittVector.ext_of_ghostComponent fun r hr ↦ ?_
  apply Int.cast_injective (α := ℚ)
  rw [ghostComponent_hasseWeilWittVector (symHom n) hr, Int.cast_natCast,
    extensionPointCount_symPower_eq_newtonPhi a hsym n hr]
  let ev : BigWittVector ℤ →+* ℚ :=
    (Int.castRingHom ℚ).comp (BigWittVector.ghostRingHom r hr)
  have hev := map_coeff_eq_newtonPhi ev (PreLambdaRing.oppositeSeries (hasseWeilWittVector a)) n
  have hev_lhs :
      ev ((PreLambdaRing.oppositeSeries (hasseWeilWittVector a)).coeff n) =
        (((PreLambdaRing.oppositeSeries (hasseWeilWittVector a)).coeff n).ghostComponent r : ℤ) :=
    by simp [ev, BigWittVector.ghostRingHom_apply]
  rw [hev_lhs] at hev
  rw [hev]
  congr 1
  ext k
  rcases k with _ | m
  · simp
  · have hm : 1 ≤ m + 1 := Nat.succ_pos m
    simp only [ev, RingHom.comp_apply, BigWittVector.ghostRingHom_apply, eq_intCast,
      PreLambdaRing.ghostComponent_oppositeSeries,
      BigWittVector.adamsOp_eq_frobenius hm,
      BigWittVector.ghostComponent_frobenius,
      ghostComponent_hasseWeilWittVector a (Nat.mul_pos hm hr),
      Int.cast_natCast, mul_comm r (m + 1)]

private lemma oppositeSeries_finset_sum_complex {ι : Type*} (s : Finset ι)
    (f : ι → BigWittVector ℂ) :
    PreLambdaRing.oppositeSeries (∑ i ∈ s, f i) =
      ∑ i ∈ s, PreLambdaRing.oppositeSeries (f i) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert i t hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, PreLambdaRing.oppositeSeries_add, ih]

private lemma oppositeSeries_zsmul_complex (k : ℤ) (P : BigWittVector ℂ) :
    PreLambdaRing.oppositeSeries (k • P) = k • PreLambdaRing.oppositeSeries P := by
  induction k using Int.induction_on with
  | zero => simp
  | succ m ih =>
    rw [add_smul, one_smul, PreLambdaRing.oppositeSeries_add, ih, add_smul, one_smul]
  | pred m ih =>
    rw [sub_smul, one_smul, sub_eq_add_neg, PreLambdaRing.oppositeSeries_add,
      PreLambdaRing.oppositeSeries_neg, ih, sub_smul, one_smul, sub_eq_add_neg]

private lemma oppositeSeries_multiset_sum_teichmuller_complex (s : Multiset ℂ) :
    PreLambdaRing.oppositeSeries ((s.map BigWittVector.teichmuller).sum) =
      (s.map doubleTeichmuller).sum := by
  induction s using Multiset.induction with
  | empty => simp
  | cons z t ih =>
    simp only [Multiset.map_cons, Multiset.sum_cons, PreLambdaRing.oppositeSeries_add,
      oppositeSeries_teichmuller_eq_doubleTeichmuller, ih]

/-- **Theorem 1.1 & Theorem 3.2 (`intro.tex` & `finitefieldcase.tex`, Eq. (5))**:
For any separated, quasi-compact, locally finite-type scheme $a : X \to \mathrm{Spec}\,F$ over a
finite field $F$ (covering all quasi-projective varieties over $F$), there exist finite multisets
$\alpha_0, \alpha_1$ of complex inverse roots such that in $W(W(\mathbb{C}))$,
$\sum_{n \ge 0} Z_W(\mathrm{Sym}^n X) u^n =
  \sum_{i \in \{0, 1\}} (-1)^i \sum_{\alpha \in \alpha_i} [[\;[\alpha]\;]]$.
Proved under standard Lean axioms via Dwork–Grothendieck rationality. -/
theorem symPowerWittSeriesOfFamily_map_complex_eq_sum_double_teichmuller
    (a : X ⟶ Spec (.of F)) [IsSeparated a] [QuasiCompact a] [LocallyOfFiniteType a]
    {sym : ℕ → Scheme.{u}} {symHom : ∀ n : ℕ, sym n ⟶ Spec (.of F)}
    (hsym : IsSymmetricPowerFamily a sym symHom) :
    ∃ α : Fin 2 → Multiset ℂ,
      BigWittVector.map (BigWittVector.map (Int.castRingHom ℂ))
          (symPowerWittSeriesOfFamily a sym symHom hsym) =
        ∑ i : Fin 2, (-1 : ℤ) ^ i.1 •
          ((α i).map doubleTeichmuller).sum := by
  obtain ⟨α, hZW⟩ := hasseWeilWittVector_map_complex_eq_sum_teichmuller a
  refine ⟨α, ?_⟩
  rw [symPowerWittSeriesOfFamily_eq_oppositeSeries a hsym,
    PreLambdaRing.map_oppositeSeries (BigWittVector.map (Int.castRingHom ℂ))
      (fun n P ↦ BigWittVector.map_lambda (Int.castRingHom ℂ) n P),
    hZW, oppositeSeries_finset_sum_complex]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [oppositeSeries_zsmul_complex, oppositeSeries_multiset_sum_teichmuller_complex]

/-- **Theorem 1.1 & Theorem 3.2 (Smooth-Proper Deligne Purity Refinement, `intro.tex` &
`finitefieldcase.tex`, Eq. (5))**:
For a smooth proper scheme $a : X \to \mathrm{Spec}\,F$ of pure relative dimension $d$ over a
finite field $F$, `AlgebraicGeometry.deligne_weil_theorem` refines the double-Teichmüller formula
to pure-weight Frobenius eigenvalues $\alpha_0, \dots, \alpha_{2d}$ with $|\alpha| = q^{i/2}$ such
that in $W(W(\mathbb{C}))$,
$\sum_{n \ge 0} Z_W(\mathrm{Sym}^n X) u^n =
  \sum_{i = 0}^{2d} (-1)^i \sum_{\alpha \in \alpha_i} [[\;[\alpha]\;]]$. -/
theorem symPowerWittSeriesOfFamily_map_complex_eq_sum_double_teichmuller_of_smoothProper
    {d : ℕ} (a : X ⟶ Spec (.of F)) [IsProper a] [SmoothOfRelativeDimension d a]
    {sym : ℕ → Scheme.{u}} {symHom : ∀ n : ℕ, sym n ⟶ Spec (.of F)}
    (hsym : IsSymmetricPowerFamily a sym symHom) :
    ∃ α : Fin (2 * d + 1) → Multiset ℂ,
      (∀ (i : Fin (2 * d + 1)), ∀ z ∈ α i,
        ‖z‖ = (Nat.card F : ℝ) ^ ((i.1 : ℝ) / 2)) ∧
      BigWittVector.map (BigWittVector.map (Int.castRingHom ℂ))
          (symPowerWittSeriesOfFamily a sym symHom hsym) =
        ∑ i : Fin (2 * d + 1), (-1 : ℤ) ^ i.1 •
          ((α i).map doubleTeichmuller).sum := by
  obtain ⟨α, hnorm, hZW⟩ :=
    hasseWeilWittVector_map_complex_eq_sum_teichmuller_of_smoothProper (d := d) a
  refine ⟨α, hnorm, ?_⟩
  rw [symPowerWittSeriesOfFamily_eq_oppositeSeries a hsym,
    PreLambdaRing.map_oppositeSeries (BigWittVector.map (Int.castRingHom ℂ))
      (fun n P ↦ BigWittVector.map_lambda (Int.castRingHom ℂ) n P),
    hZW, oppositeSeries_finset_sum_complex]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [oppositeSeries_zsmul_complex, oppositeSeries_multiset_sum_teichmuller_complex]

end SymmetricPowerMacDonald

end Papers.arxiv_1707_03479
