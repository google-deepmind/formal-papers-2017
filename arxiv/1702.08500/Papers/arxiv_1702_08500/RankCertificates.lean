module

public import PaperLib.AlgebraicGeometry.EllipticCurve.SpecialAut
public import TauCeti.AlgebraicGeometry.EllipticCurve.MordellWeil.FinitelyGenerated
public import TauCeti.AlgebraicGeometry.EllipticCurve.NormalForms
import PaperLib.AlgebraicGeometry.EllipticCurve.QuarticModel
import PaperLib.NumberTheory.EllipticCurve.TorsionIntegralPoints.Denominator
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.Basic

/-!
# Mordell–Weil Rank Certificates over $\mathbb{Q}$

This module develops reusable Mordell–Weil rank-$\ge 1$ and rank-$\ge 2$ certification theorems
for elliptic curves over $\mathbb{Q}$ under standard Lean axioms, supporting the positive-rank
and rank-$2$ curve verifications in `arXiv:1702.08500v1` (Farzali Izadi and Mehdi Baghalaghdam).
All declarations in this module live inside `namespace Papers.arxiv_1702_08500`.

## Main declarations

- **Mordell–Weil positive-rank characterizations**:
  - `WeierstrassCurve.finrank_point_pos_iff_exists_not_isOfFinAddOrder`:
    `0 < Module.finrank ℤ W.toAffine.Point` holds if and only if $W(\mathbb{Q})$ contains a point of
    infinite additive order.
  - `WeierstrassCurve.infinite_affine_x_of_finrank_pos`,
    `WeierstrassCurve.infinite_affine_equation_ne_zero_of_finrank_pos`:
    positive Mordell–Weil rank yields infinitely many $x \in \mathbb{Q}$ (and pairs
    $(x, y) \in \mathbb{Q}^2$) satisfying `W.toAffine.Equation x y` with $y \neq 0$.
- **Short-model scaling and non-integral coordinate rank-$\ge 1$ certificates**:
  - `WeierstrassCurve.shortIntCurve`:
    integral normal-form curve $Y^2 = X^3 + A_2 X^2 + A_4 X + A_6$.
  - `WeierstrassCurve.not_isOfFinAddOrder_of_den_ne_one`,
    `AddCommGroup.not_isOfFinAddOrder_of_nsmul`:
    any point (or positive multiple) with non-integral $x$-coordinate on an integral model with
    even $a_1$ has infinite additive order.
  - `WeierstrassCurve.scaleHom_smul_eq_shortIntCurve`,
    `WeierstrassCurve.scaleShortIntPointEquiv`,
    `WeierstrassCurve.shortIntDoubleSlope`, `WeierstrassCurve.shortIntDoubleX`,
    `WeierstrassCurve.shortIntDoubleY`, `WeierstrassCurve.shortIntAddX`,
    `WeierstrassCurve.shortIntAddY`:
    admissible scaling via `WeierstrassCurve.VariableChange.scaleHom` to `shortIntCurve` and
    explicit rational doubling and chord-addition coordinate formulas.
  - `WeierstrassCurve.one_le_finrank_of_scale_shortInt_m1`,
    `WeierstrassCurve.one_le_finrank_of_scale_shortInt_m2`,
    `WeierstrassCurve.one_le_finrank_of_scale_shortInt_m4`:
    rank-$\ge 1$ and infinite-order certificates from non-integrality of $x(Q)$, $x(2 Q)$, or
    $x(4 Q)$.
- **Rank-$\ge 2$ certificates via finite-field `2`-descent obstructions**:
  - `AddCommGroup.linearIndependent_int_pair_of_unique_two_torsion`,
    `AddCommGroup.linearIndependent_int_pair_of_two_torsion_free`,
    `AddCommGroup.two_le_finrank_of_two_torsion_free`:
    $\mathbb{Z}$-linear independence and rank-$\ge 2$ criteria in abelian groups from
    non-divisibility by $2$.
  - `WeierstrassCurve.two_nsmul_eq_zero_imp_zero_of_zmod_no_root`,
    `WeierstrassCurve.two_nsmul_eq_zero_imp_eq_zero_or_eq_of_zmod_cofactor_no_root`:
    `ZMod q` criteria bounding rational $2$-torsion on `shortIntCurve`.
  - `WeierstrassCurve.modPNoHalving`,
    `WeierstrassCurve.not_mem_range_two_nsmul_of_zmod_obstruction`,
    `WeierstrassCurve.not_mem_range_two_nsmul_of_zmod_obstruction_rat`:
    decidable `ZMod p` halving obstruction via `exists_eq_two_smul_iff`, $p$-adic denominator
    integrality, and Euler's criterion.
  - `WeierstrassCurve.two_le_finrank_of_scale_shortInt`,
    `WeierstrassCurve.two_le_finrank_of_scale_shortInt_one_two_torsion`:
    rank-$\ge 2$ and $\mathbb{Z}$-linear independence wrappers for scaled rational curves.

## Source correspondence

- `main.tex` (`arXiv:1702.08500v1`):
  - Positive-rank infinite-solution steps in Main Theorems `2.1` and `3.1` and Remark `2.2`:
    `WeierstrassCurve.finrank_point_pos_iff_exists_not_isOfFinAddOrder`,
    `WeierstrassCurve.infinite_affine_x_of_finrank_pos`,
    `WeierstrassCurve.infinite_affine_equation_ne_zero_of_finrank_pos`.
  - Rank-$1$ and rank-$2$ generator verifications across Examples `1`–`9`:
    `WeierstrassCurve.one_le_finrank_of_scale_shortInt_m1`,
    `WeierstrassCurve.one_le_finrank_of_scale_shortInt_m2`,
    `WeierstrassCurve.one_le_finrank_of_scale_shortInt_m4`,
    `WeierstrassCurve.two_le_finrank_of_scale_shortInt`,
    `WeierstrassCurve.two_le_finrank_of_scale_shortInt_one_two_torsion`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_1702_08500

open Polynomial

namespace AddCommGroup

/-! ### 0. Abelian-group infinite-order and `2`-descent linear-independence criteria -/

/-- In any additive commutative group, if a natural multiple `m • P` does not have finite additive
order, then neither does `P`. -/
theorem not_isOfFinAddOrder_of_nsmul {G : Type*} [AddCommGroup G] {P : G} {m : ℕ}
    (hm : ¬ IsOfFinAddOrder (m • P)) : ¬ IsOfFinAddOrder P := by
  intro hP
  apply hm
  rw [isOfFinAddOrder_iff_nsmul_eq_zero] at hP ⊢
  obtain ⟨n, hn, hnP⟩ := hP
  refine ⟨n, hn, ?_⟩
  rw [← mul_nsmul, mul_comm, mul_nsmul, hnP, nsmul_zero]

/-- In any additive commutative group $G$ whose $2$-torsion is contained in $\{0, T\}$, if every
nonzero element of $\{0, T\}$ and all six cosets $P_1, P_2, P_1 + P_2, P_1 + T, P_2 + T,
P_1 + P_2 + T$ lie outside $2 \bullet G$, then `![P₁, P₂]` is $\mathbb{Z}$-linearly independent. -/
theorem linearIndependent_int_pair_of_unique_two_torsion {G : Type*} [AddCommGroup G]
    {P₁ P₂ T : G}
    (h2tor : ∀ g : G, (2 : ℕ) • g = 0 → g = 0 ∨ g = T)
    (hT : T ≠ 0 → T ∉ Set.range ((2 : ℕ) • · : G → G))
    (h1 : P₁ ∉ Set.range ((2 : ℕ) • · : G → G))
    (h2 : P₂ ∉ Set.range ((2 : ℕ) • · : G → G))
    (h12 : P₁ + P₂ ∉ Set.range ((2 : ℕ) • · : G → G))
    (h1T : P₁ + T ∉ Set.range ((2 : ℕ) • · : G → G))
    (h2T : P₂ + T ∉ Set.range ((2 : ℕ) • · : G → G))
    (h12T : P₁ + P₂ + T ∉ Set.range ((2 : ℕ) • · : G → G)) :
    LinearIndependent ℤ ![P₁, P₂] := by
  have h4 : ∀ g : G, (2 : ℕ) • ((2 : ℕ) • g) = 0 → (2 : ℕ) • g = 0 := by
    intro g hg
    rcases h2tor ((2 : ℕ) • g) hg with h0 | hTg
    · exact h0
    · by_cases hT0 : T = 0
      · exact hTg.trans hT0
      · exact absurd ⟨g, hTg⟩ (hT hT0)
  have hneg_tor : ∀ t : G, (2 : ℕ) • t = 0 → -t = t := by
    intro t ht
    rw [two_nsmul] at ht
    exact neg_eq_iff_add_eq_zero.mpr ht
  have key : ∀ n : ℕ, ∀ a₁ a₂ : ℤ, a₁.natAbs + a₂.natAbs = n →
      (2 : ℕ) • (a₁ • P₁ + a₂ • P₂) = 0 → a₁ = 0 ∧ a₂ = 0 := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro a₁ a₂ hsum hrel
      by_contra hne
      set t : G := a₁ • P₁ + a₂ • P₂
      have ht_neg : -t = t := hneg_tor t hrel
      have h2neg : ∀ b₁ b₂ : ℤ,
          (2 : ℕ) • (-(b₁ • P₁ + b₂ • P₂)) = -((2 * b₁) • P₁ + (2 * b₂) • P₂) := by
        intro b₁ b₂
        rw [smul_neg, neg_inj, smul_add, ← natCast_zsmul, ← natCast_zsmul, mul_smul, mul_smul]
        rfl
      rcases Int.emod_two_eq_zero_or_one a₁ with ha₁ | ha₁ <;>
        rcases Int.emod_two_eq_zero_or_one a₂ with ha₂ | ha₂
      · set b₁ : ℤ := a₁ / 2
        set b₂ : ℤ := a₂ / 2
        have ha₁_eq : a₁ = 2 * b₁ := by omega
        have ha₂_eq : a₂ = 2 * b₂ := by omega
        have hlt : b₁.natAbs + b₂.natAbs < n := by omega
        have hb_rel : (2 : ℕ) • (b₁ • P₁ + b₂ • P₂) = 0 := by
          apply h4
          have hsmul : (2 : ℕ) • (b₁ • P₁ + b₂ • P₂) = a₁ • P₁ + a₂ • P₂ := by
            rw [ha₁_eq, ha₂_eq, smul_add, ← natCast_zsmul, ← natCast_zsmul,
              mul_smul, mul_smul]
            rfl
          rwa [hsmul]
        obtain ⟨hb₁0, hb₂0⟩ := ih (b₁.natAbs + b₂.natAbs) hlt b₁ b₂ rfl hb_rel
        exact hne ⟨by omega, by omega⟩
      · set b₁ : ℤ := a₁ / 2
        set b₂ : ℤ := (a₂ - 1) / 2
        have ha₁_eq : a₁ = 2 * b₁ := by omega
        have ha₂_eq : a₂ = 2 * b₂ + 1 := by omega
        have hmem : P₂ + t ∈ Set.range ((2 : ℕ) • · : G → G) := by
          refine ⟨-(b₁ • P₁ + b₂ • P₂), ?_⟩
          dsimp only
          rw [h2neg, ← ht_neg]
          dsimp only [t]
          rw [ha₁_eq, ha₂_eq, add_smul, one_smul]
          abel
        rcases h2tor t hrel with ht0 | htT
        · rw [ht0, add_zero] at hmem
          exact h2 hmem
        · rw [htT] at hmem
          exact h2T hmem
      · set b₁ : ℤ := (a₁ - 1) / 2
        set b₂ : ℤ := a₂ / 2
        have ha₁_eq : a₁ = 2 * b₁ + 1 := by omega
        have ha₂_eq : a₂ = 2 * b₂ := by omega
        have hmem : P₁ + t ∈ Set.range ((2 : ℕ) • · : G → G) := by
          refine ⟨-(b₁ • P₁ + b₂ • P₂), ?_⟩
          dsimp only
          rw [h2neg, ← ht_neg]
          dsimp only [t]
          rw [ha₁_eq, ha₂_eq, add_smul, one_smul]
          abel
        rcases h2tor t hrel with ht0 | htT
        · rw [ht0, add_zero] at hmem
          exact h1 hmem
        · rw [htT] at hmem
          exact h1T hmem
      · set b₁ : ℤ := (a₁ - 1) / 2
        set b₂ : ℤ := (a₂ - 1) / 2
        have ha₁_eq : a₁ = 2 * b₁ + 1 := by omega
        have ha₂_eq : a₂ = 2 * b₂ + 1 := by omega
        have hmem : P₁ + P₂ + t ∈ Set.range ((2 : ℕ) • · : G → G) := by
          refine ⟨-(b₁ • P₁ + b₂ • P₂), ?_⟩
          dsimp only
          rw [h2neg, ← ht_neg]
          dsimp only [t]
          rw [ha₁_eq, ha₂_eq, add_smul, add_smul, one_smul, one_smul]
          abel
        rcases h2tor t hrel with ht0 | htT
        · rw [ht0, add_zero] at hmem
          exact h12 hmem
        · rw [htT] at hmem
          exact h12T hmem
  rw [Fintype.linearIndependent_iff]
  intro g hg
  rw [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at hg
  have h2g : (2 : ℕ) • (g 0 • P₁ + g 1 • P₂) = 0 := by
    rw [hg, nsmul_zero]
  obtain ⟨hg0, hg1⟩ := key ((g 0).natAbs + (g 1).natAbs) (g 0) (g 1) rfl h2g
  intro i
  fin_cases i
  · exact hg0
  · exact hg1

/-- In any $2$-torsion-free additive commutative group $G$, if $P_1, P_2, P_1 + P_2$ all lie
outside `Set.range ((2 : ℕ) • ·)`, then `![P₁, P₂]` is $\mathbb{Z}$-linearly independent. -/
theorem linearIndependent_int_pair_of_two_torsion_free {G : Type*} [AddCommGroup G]
    {P₁ P₂ : G}
    (h2tor : ∀ g : G, (2 : ℕ) • g = 0 → g = 0)
    (h1 : P₁ ∉ Set.range ((2 : ℕ) • · : G → G))
    (h2 : P₂ ∉ Set.range ((2 : ℕ) • · : G → G))
    (h12 : P₁ + P₂ ∉ Set.range ((2 : ℕ) • · : G → G)) :
    LinearIndependent ℤ ![P₁, P₂] :=
  linearIndependent_int_pair_of_unique_two_torsion (T := 0)
    (fun g hg ↦ Or.inl (h2tor g hg)) (fun h ↦ absurd rfl h)
    h1 h2 h12 (by simpa only [add_zero] using h1) (by simpa only [add_zero] using h2)
    (by simpa only [add_zero] using h12)

/-- In any finitely generated $2$-torsion-free additive commutative group $G$, if
$P_1, P_2, P_1 + P_2 \notin 2 \bullet G$, then `2 ≤ Module.finrank ℤ G`. -/
theorem two_le_finrank_of_two_torsion_free {G : Type*} [AddCommGroup G] [Module.Finite ℤ G]
    {P₁ P₂ : G}
    (h2tor : ∀ g : G, (2 : ℕ) • g = 0 → g = 0)
    (h1 : P₁ ∉ Set.range ((2 : ℕ) • · : G → G))
    (h2 : P₂ ∉ Set.range ((2 : ℕ) • · : G → G))
    (h12 : P₁ + P₂ ∉ Set.range ((2 : ℕ) • · : G → G)) :
    2 ≤ Module.finrank ℤ G := by
  have hli := linearIndependent_int_pair_of_two_torsion_free h2tor h1 h2 h12
  simpa only [Fintype.card_fin] using hli.fintype_card_le_finrank

end AddCommGroup

namespace WeierstrassCurve

open _root_.WeierstrassCurve

/-! ### 1. Mordell–Weil positive-rank characterizations over `ℚ` -/

section PositiveRank

/-- In any additive commutative group, existence of a nonzero integer multiple vanishing at `P` is
equivalent to `IsOfFinAddOrder P`. -/
private lemma exists_ne_zero_zsmul_eq_zero_iff_isOfFinAddOrder {G : Type*} [AddCommGroup G]
    (P : G) : (∃ a : ℤ, a ≠ 0 ∧ a • P = 0) ↔ IsOfFinAddOrder P := by
  rw [isOfFinAddOrder_iff_nsmul_eq_zero]
  constructor
  · rintro ⟨a, ha, haP⟩
    refine ⟨a.natAbs, Int.natAbs_pos.mpr ha, ?_⟩
    rw [← natCast_zsmul]
    rcases le_or_gt 0 a with hnonneg | hneg
    · rwa [Int.ofNat_natAbs_of_nonneg hnonneg]
    · rw [Int.ofNat_natAbs_of_nonpos hneg.le, neg_smul, haP, neg_zero]
  · rintro ⟨n, hn, hnP⟩
    exact ⟨(n : ℤ), Int.natCast_ne_zero.mpr hn.ne', by rwa [natCast_zsmul]⟩

/-- For an elliptic curve $W$ over $\mathbb{Q}$, the Mordell–Weil rank
`Module.finrank ℤ W.toAffine.Point` is positive if and only if $W(\mathbb{Q})$ admits a point of
infinite additive order. -/
theorem finrank_point_pos_iff_exists_not_isOfFinAddOrder (W : WeierstrassCurve ℚ)
    [W.IsElliptic] :
    0 < Module.finrank ℤ W.toAffine.Point ↔ ∃ P : W.toAffine.Point, ¬ IsOfFinAddOrder P := by
  have : Module.Finite ℤ W.toAffine.Point := Affine.moduleFinite_point_of_numberField
  rw [Nat.pos_iff_ne_zero, ne_eq, Module.finrank_eq_zero_iff]
  push Not
  simp_rw [← exists_ne_zero_zsmul_eq_zero_iff_isOfFinAddOrder]
  push Not
  rfl

/-- If an elliptic curve $W$ over $\mathbb{Q}$ has positive Mordell–Weil rank, there exist
infinitely many $x \in \mathbb{Q}$ admitting $y \in \mathbb{Q}$ with `W.toAffine.Equation x y` and
$y \neq 0$. -/
theorem infinite_affine_x_of_finrank_pos {W : WeierstrassCurve ℚ} [W.IsElliptic]
    (h : 0 < Module.finrank ℤ W.toAffine.Point) :
    {x : ℚ | ∃ y : ℚ, W.toAffine.Equation x y ∧ y ≠ 0}.Infinite := by
  have : Infinite W.toAffine.Point := (infinite_point_iff_finrank_pos_numberField W).mpr h
  have huniv : (Set.univ : Set W.toAffine.Point).Infinite := Set.infinite_univ
  let π : W.toAffine.Point → ℚ := fun P ↦ P.xRep 0
  have hπ_inf : (π '' Set.univ).Infinite := by
    intro hfin
    have hfib : ∀ x ∈ π '' Set.univ, (π ⁻¹' {x}).Finite := fun x _ ↦
      W.toAffine.finite_preimage_xRep0 x
    have hsub : (Set.univ : Set W.toAffine.Point) ⊆ ⋃ x ∈ π '' Set.univ, π ⁻¹' {x} :=
      fun P hP ↦ Set.mem_biUnion (Set.mem_image_of_mem π hP) rfl
    exact huniv ((hfin.biUnion hfib).subset hsub)
  have hroots_fin : {x : ℚ | W.toAffine.f.eval x = 0}.Finite := by
    refine (W.toAffine.f.roots.toFinset : Set ℚ).toFinite.subset ?_
    intro x hx
    exact Finset.mem_coe.mpr (Multiset.mem_toFinset.mpr ((mem_roots W.toAffine.f_ne_zero).mpr hx))
  let Bad : Set ℚ := insert (1 : ℚ) {x : ℚ | W.toAffine.f.eval x = 0}
  have hBad_fin : Bad.Finite := hroots_fin.insert 1
  refine (hπ_inf.sdiff hBad_fin).mono ?_
  rintro x ⟨⟨P, -, hPx⟩, hxBad⟩
  rcases P with _ | ⟨x', y, hns⟩
  · have hx1 : x = 1 := by
      simpa only [π, ← Affine.Point.zero_def, Affine.Point.xRep_zero, Matrix.cons_val_zero] using
        hPx.symm
    exact absurd (Set.mem_insert_iff.mpr (Or.inl hx1)) hxBad
  · have hx' : x = x' := by
      simpa only [π, Affine.Point.xRep_some, Matrix.cons_val_zero] using hPx.symm
    subst hx'
    refine ⟨y, hns.1, ?_⟩
    intro hy0
    have heq := hns.1
    rw [hy0, Affine.equation_iff] at heq
    have hf0 : W.toAffine.f.eval x = 0 := by
      rw [W.toAffine.eval_f]
      linear_combination -heq
    exact hxBad (Set.mem_insert_of_mem 1 hf0)

/-- If an elliptic curve $W$ over $\mathbb{Q}$ has positive Mordell–Weil rank, there exist
infinitely many rational pairs $(x, y) \in \mathbb{Q}^2$ satisfying `W.toAffine.Equation x y` with
$y \neq 0$. -/
theorem infinite_affine_equation_ne_zero_of_finrank_pos {W : WeierstrassCurve ℚ} [W.IsElliptic]
    (h : 0 < Module.finrank ℤ W.toAffine.Point) :
    {p : ℚ × ℚ | W.toAffine.Equation p.1 p.2 ∧ p.2 ≠ 0}.Infinite := by
  have hx := infinite_affine_x_of_finrank_pos h
  have hsub : {x : ℚ | ∃ y : ℚ, W.toAffine.Equation x y ∧ y ≠ 0} ⊆
      Prod.fst '' {p : ℚ × ℚ | W.toAffine.Equation p.1 p.2 ∧ p.2 ≠ 0} := by
    rintro x ⟨y, heq, hy⟩
    exact ⟨(x, y), ⟨heq, hy⟩, rfl⟩
  exact (hx.mono hsub).of_image Prod.fst

end PositiveRank

/-! ### 2. Short-model scaling and non-integral coordinate rank-$\ge 1$ certificates -/

section ShortModel

/-- The integral Weierstrass curve $Y^2 = X^3 + A_2 X^2 + A_4 X + A_6$ (`a₁ = 0`, `a₃ = 0`). -/
def shortIntCurve (A₂ A₄ A₆ : ℤ) : WeierstrassCurve ℤ :=
  ⟨0, A₂, 0, A₄, A₆⟩

/-- Definitional unfolding of `WeierstrassCurve.shortIntCurve`. -/
theorem shortIntCurve_def (A₂ A₄ A₆ : ℤ) :
    shortIntCurve A₂ A₄ A₆ = (⟨0, A₂, 0, A₄, A₆⟩ : WeierstrassCurve ℤ) :=
  rfl

/-- The $a_1$-coefficient of `WeierstrassCurve.shortIntCurve` is $0$. -/
@[simp, grind =]
theorem shortIntCurve_a₁ (A₂ A₄ A₆ : ℤ) : (shortIntCurve A₂ A₄ A₆).a₁ = 0 :=
  rfl

/-- The $a_2$-coefficient of `WeierstrassCurve.shortIntCurve` is $A_2$. -/
@[simp, grind =]
theorem shortIntCurve_a₂ (A₂ A₄ A₆ : ℤ) : (shortIntCurve A₂ A₄ A₆).a₂ = A₂ :=
  rfl

/-- The $a_3$-coefficient of `WeierstrassCurve.shortIntCurve` is $0$. -/
@[simp, grind =]
theorem shortIntCurve_a₃ (A₂ A₄ A₆ : ℤ) : (shortIntCurve A₂ A₄ A₆).a₃ = 0 :=
  rfl

/-- The $a_4$-coefficient of `WeierstrassCurve.shortIntCurve` is $A_4$. -/
@[simp, grind =]
theorem shortIntCurve_a₄ (A₂ A₄ A₆ : ℤ) : (shortIntCurve A₂ A₄ A₆).a₄ = A₄ :=
  rfl

/-- The $a_6$-coefficient of `WeierstrassCurve.shortIntCurve` is $A_6$. -/
@[simp, grind =]
theorem shortIntCurve_a₆ (A₂ A₄ A₆ : ℤ) : (shortIntCurve A₂ A₄ A₆).a₆ = A₆ :=
  rfl

/-- `shortIntCurve A₂ A₄ A₆` has even `a₁` (`a₁ = 0`). -/
theorem even_a₁_shortIntCurve (A₂ A₄ A₆ : ℤ) : Even (shortIntCurve A₂ A₄ A₆).a₁ :=
  ⟨0, rfl⟩

/-- `shortIntCurve A₂ A₄ A₆` is in characteristic-$\neq 2$ normal form over $\mathbb{Z}$. -/
instance instIsCharNeTwoNFShortIntCurve (A₂ A₄ A₆ : ℤ) :
    (shortIntCurve A₂ A₄ A₆).IsCharNeTwoNF where
  a₁ := rfl
  a₃ := rfl

/-- Ellipticity criterion for `(shortIntCurve A₂ A₄ A₆).baseChange ℚ` from nonvanishing of the
cubic discriminant $A_2^2 A_4^2 - 4 A_4^3 - 4 A_2^3 A_6 - 27 A_6^2 + 18 A_2 A_4 A_6$. -/
theorem isElliptic_baseChange_shortIntCurve_of_discr_ne_zero {A₂ A₄ A₆ : ℤ}
    (hΔ : A₂ ^ 2 * A₄ ^ 2 - 4 * A₄ ^ 3 - 4 * A₂ ^ 3 * A₆ - 27 * A₆ ^ 2 +
      18 * A₂ * A₄ * A₆ ≠ 0) :
    ((shortIntCurve A₂ A₄ A₆).baseChange ℚ).IsElliptic := by
  rw [isElliptic_iff, isUnit_iff_ne_zero]
  have hΔ_int : (shortIntCurve A₂ A₄ A₆).Δ =
      16 * (A₂ ^ 2 * A₄ ^ 2 - 4 * A₄ ^ 3 - 4 * A₂ ^ 3 * A₆ - 27 * A₆ ^ 2 +
        18 * A₂ * A₄ * A₆) := by
    rw [Δ_of_isCharNeTwoNF]
    simp only [shortIntCurve_a₂, shortIntCurve_a₄, shortIntCurve_a₆]
    ring
  have hΔ_ne : (shortIntCurve A₂ A₄ A₆).Δ ≠ 0 := by
    rw [hΔ_int]
    exact mul_ne_zero (by decide) hΔ
  rw [baseChange, map_Δ, eq_intCast]
  exact Int.cast_ne_zero.mpr hΔ_ne

/-- On an integral Weierstrass model $W_0$ with even $a_1$, any rational nonsingular point whose
$x$-coordinate has denominator $\neq 1$ has infinite additive order. -/
theorem not_isOfFinAddOrder_of_den_ne_one {W₀ : WeierstrassCurve ℤ} (ha₁ : Even W₀.a₁)
    {x y : ℚ} (hns : (W₀.baseChange ℚ).toAffine.Nonsingular x y) (hx : x.den ≠ 1) :
    ¬ IsOfFinAddOrder (Affine.Point.some x y hns) := by
  intro htor
  obtain ⟨⟨x₀, hx₀⟩, -⟩ := PaperLib.WeierstrassCurve.isInteger_of_torsion_of_even_a₁ ha₁ hns htor
  have hden : x.den = 1 := by
    rw [← hx₀]
    exact Rat.den_intCast x₀
  exact hx hden

/-- Acting by `VariableChange.scaleHom (Units.mk0 u⁻¹ (inv_ne_zero hu))` on a rational curve $W$
with $a_1 = a_3 = 0$ and $u^2 a_2 = A_2$, $u^4 a_4 = A_4$, $u^6 a_6 = A_6$ yields
`(shortIntCurve A₂ A₄ A₆).baseChange ℚ`. -/
theorem scaleHom_smul_eq_shortIntCurve {W : WeierstrassCurve ℚ}
    (ha₁ : W.a₁ = 0) (ha₃ : W.a₃ = 0) {u : ℚ} (hu : u ≠ 0) {A₂ A₄ A₆ : ℤ}
    (ha₂ : u ^ 2 * W.a₂ = A₂) (ha₄ : u ^ 4 * W.a₄ = A₄) (ha₆ : u ^ 6 * W.a₆ = A₆) :
    VariableChange.scaleHom (Units.mk0 u⁻¹ (inv_ne_zero hu)) • W =
      (shortIntCurve A₂ A₄ A₆).baseChange ℚ := by
  ext
  · simp [variableChange_a₁, ha₁, baseChange]
  · simp [variableChange_a₂, ha₁, ha₂, baseChange]
  · simp [variableChange_a₃, ha₁, ha₃, baseChange]
  · simp [variableChange_a₄, ha₁, ha₃, ha₄, baseChange]
  · simp [variableChange_a₆, ha₁, ha₃, ha₆, baseChange]

/-- Ellipticity of a rational curve $W$ (`a₁ = a₃ = 0`) scaled by $u \neq 0$ to
`shortIntCurve A₂ A₄ A₆` with nonzero cubic discriminant. -/
theorem isElliptic_of_scale_shortIntCurve {W : WeierstrassCurve ℚ}
    (ha₁ : W.a₁ = 0) (ha₃ : W.a₃ = 0) {u : ℚ} (hu : u ≠ 0) {A₂ A₄ A₆ : ℤ}
    (ha₂ : u ^ 2 * W.a₂ = A₂) (ha₄ : u ^ 4 * W.a₄ = A₄) (ha₆ : u ^ 6 * W.a₆ = A₆)
    (hΔ : A₂ ^ 2 * A₄ ^ 2 - 4 * A₄ ^ 3 - 4 * A₂ ^ 3 * A₆ - 27 * A₆ ^ 2 +
      18 * A₂ * A₄ * A₆ ≠ 0) :
    W.IsElliptic := by
  have : ((shortIntCurve A₂ A₄ A₆).baseChange ℚ).IsElliptic :=
    isElliptic_baseChange_shortIntCurve_of_discr_ne_zero hΔ
  let C := VariableChange.scaleHom (Units.mk0 u⁻¹ (inv_ne_zero hu))
  have hsmul : C • W = (shortIntCurve A₂ A₄ A₆).baseChange ℚ :=
    scaleHom_smul_eq_shortIntCurve ha₁ ha₃ hu ha₂ ha₄ ha₆
  have : (C • W).IsElliptic := hsmul ▸ inferInstance
  have hinv : C⁻¹ • (C • W) = W := inv_smul_smul C W
  exact hinv ▸ inferInstance

/-- Group isomorphism from $W(\mathbb{Q})$ to `(shortIntCurve A₂ A₄ A₆)(ℚ)` sending $(x, y)$ to
$(u^2 x, u^3 y)$. -/
def scaleShortIntPointEquiv {W : WeierstrassCurve ℚ}
    (ha₁ : W.a₁ = 0) (ha₃ : W.a₃ = 0) {u : ℚ} (hu : u ≠ 0) {A₂ A₄ A₆ : ℤ}
    (ha₂ : u ^ 2 * W.a₂ = A₂) (ha₄ : u ^ 4 * W.a₄ = A₄) (ha₆ : u ^ 6 * W.a₆ = A₆) :
    W.toAffine.Point ≃+ ((shortIntCurve A₂ A₄ A₆).baseChange ℚ).toAffine.Point :=
  (Affine.Point.addEquivVariableChange W
    (VariableChange.scaleHom (Units.mk0 u⁻¹ (inv_ne_zero hu)))).symm.trans
      (AddEquiv.cast (M := fun V : WeierstrassCurve ℚ ↦ V.toAffine.Point)
        (scaleHom_smul_eq_shortIntCurve ha₁ ha₃ hu ha₂ ha₄ ha₆))

/-- Definitional unfolding of `WeierstrassCurve.scaleShortIntPointEquiv`. -/
theorem scaleShortIntPointEquiv_def {W : WeierstrassCurve ℚ}
    (ha₁ : W.a₁ = 0) (ha₃ : W.a₃ = 0) {u : ℚ} (hu : u ≠ 0) {A₂ A₄ A₆ : ℤ}
    (ha₂ : u ^ 2 * W.a₂ = A₂) (ha₄ : u ^ 4 * W.a₄ = A₄) (ha₆ : u ^ 6 * W.a₆ = A₆) :
    scaleShortIntPointEquiv ha₁ ha₃ hu ha₂ ha₄ ha₆ =
      (Affine.Point.addEquivVariableChange W
        (VariableChange.scaleHom (Units.mk0 u⁻¹ (inv_ne_zero hu)))).symm.trans
          (AddEquiv.cast (M := fun V : WeierstrassCurve ℚ ↦ V.toAffine.Point)
            (scaleHom_smul_eq_shortIntCurve ha₁ ha₃ hu ha₂ ha₄ ha₆)) :=
  rfl

/-- Explicit coordinate action of `scaleShortIntPointEquiv` on an affine nonsingular point
`(x, y)`: it maps `(x, y)` to `(u^2 * x, u^3 * y)`. -/
theorem scaleShortIntPointEquiv_some {W : WeierstrassCurve ℚ}
    (ha₁ : W.a₁ = 0) (ha₃ : W.a₃ = 0) {u : ℚ} (hu : u ≠ 0) {A₂ A₄ A₆ : ℤ}
    (ha₂ : u ^ 2 * W.a₂ = A₂) (ha₄ : u ^ 4 * W.a₄ = A₄) (ha₆ : u ^ 6 * W.a₆ = A₆)
    {x y : ℚ} (hns : W.toAffine.Nonsingular x y)
    (hns' : ((shortIntCurve A₂ A₄ A₆).baseChange ℚ).toAffine.Nonsingular
      (u ^ 2 * x) (u ^ 3 * y)) :
    scaleShortIntPointEquiv ha₁ ha₃ hu ha₂ ha₄ ha₆ (Affine.Point.some x y hns) =
      Affine.Point.some (u ^ 2 * x) (u ^ 3 * y) hns' := by
  rw [scaleShortIntPointEquiv_def, AddEquiv.trans_apply,
    Affine.Point.coe_addEquivVariableChange_symm, Affine.Point.equivVariableChange_symm_some,
    AddEquiv.cast_apply,
    Affine.Point.cast_some (scaleHom_smul_eq_shortIntCurve ha₁ ha₃ hu ha₂ ha₄ ha₆),
    Affine.Point.some.injEq]
  simp [VariableChange.inv_def]

/-- Scaling $W$ to `shortIntCurve A₂ A₄ A₆` preserves the Mordell–Weil rank
`Module.finrank ℤ`. -/
theorem finrank_eq_of_scale_shortIntCurve {W : WeierstrassCurve ℚ}
    (ha₁ : W.a₁ = 0) (ha₃ : W.a₃ = 0) {u : ℚ} (hu : u ≠ 0) {A₂ A₄ A₆ : ℤ}
    (ha₂ : u ^ 2 * W.a₂ = A₂) (ha₄ : u ^ 4 * W.a₄ = A₄) (ha₆ : u ^ 6 * W.a₆ = A₆) :
    Module.finrank ℤ W.toAffine.Point =
      Module.finrank ℤ ((shortIntCurve A₂ A₄ A₆).baseChange ℚ).toAffine.Point :=
  (scaleShortIntPointEquiv ha₁ ha₃ hu ha₂ ha₄ ha₆).toIntLinearEquiv.finrank_eq

/-- Tangent slope $(3 X^2 + 2 A_2 X + A_4) / (2 Y)$ for doubling a point $(X, Y)$ with $Y \neq 0$
on `shortIntCurve A₂ A₄ A₆`. -/
def shortIntDoubleSlope (A₂ A₄ : ℤ) (X Y : ℚ) : ℚ :=
  (3 * X ^ 2 + 2 * (A₂ : ℚ) * X + (A₄ : ℚ)) / (2 * Y)

/-- Definitional unfolding of `WeierstrassCurve.shortIntDoubleSlope`. -/
theorem shortIntDoubleSlope_def (A₂ A₄ : ℤ) (X Y : ℚ) :
    shortIntDoubleSlope A₂ A₄ X Y = (3 * X ^ 2 + 2 * (A₂ : ℚ) * X + (A₄ : ℚ)) / (2 * Y) :=
  rfl

/-- Simplification lemma evaluating `WeierstrassCurve.shortIntDoubleSlope`. -/
@[simp, grind =]
theorem shortIntDoubleSlope_apply (A₂ A₄ : ℤ) (X Y : ℚ) :
    shortIntDoubleSlope A₂ A₄ X Y = (3 * X ^ 2 + 2 * (A₂ : ℚ) * X + (A₄ : ℚ)) / (2 * Y) :=
  rfl

/-- The $X$-coordinate $\ell^2 - A_2 - 2 X$ of $2 \cdot (X, Y)$ on `shortIntCurve A₂ A₄ A₆` when
$Y \neq 0$. -/
def shortIntDoubleX (A₂ A₄ : ℤ) (X Y : ℚ) : ℚ :=
  shortIntDoubleSlope A₂ A₄ X Y ^ 2 - (A₂ : ℚ) - 2 * X

/-- Definitional unfolding of `WeierstrassCurve.shortIntDoubleX`. -/
theorem shortIntDoubleX_def (A₂ A₄ : ℤ) (X Y : ℚ) :
    shortIntDoubleX A₂ A₄ X Y = shortIntDoubleSlope A₂ A₄ X Y ^ 2 - (A₂ : ℚ) - 2 * X :=
  rfl

/-- Simplification lemma evaluating `WeierstrassCurve.shortIntDoubleX`. -/
@[simp, grind =]
theorem shortIntDoubleX_apply (A₂ A₄ : ℤ) (X Y : ℚ) :
    shortIntDoubleX A₂ A₄ X Y = shortIntDoubleSlope A₂ A₄ X Y ^ 2 - (A₂ : ℚ) - 2 * X :=
  rfl

/-- The $Y$-coordinate $-(\ell (X_2 - X) + Y)$ of $2 \cdot (X, Y)$ on `shortIntCurve A₂ A₄ A₆`
when $Y \neq 0$. -/
def shortIntDoubleY (A₂ A₄ : ℤ) (X Y : ℚ) : ℚ :=
  -(shortIntDoubleSlope A₂ A₄ X Y * (shortIntDoubleX A₂ A₄ X Y - X) + Y)

/-- Definitional unfolding of `WeierstrassCurve.shortIntDoubleY`. -/
theorem shortIntDoubleY_def (A₂ A₄ : ℤ) (X Y : ℚ) :
    shortIntDoubleY A₂ A₄ X Y =
      -(shortIntDoubleSlope A₂ A₄ X Y * (shortIntDoubleX A₂ A₄ X Y - X) + Y) :=
  rfl

/-- Simplification lemma evaluating `WeierstrassCurve.shortIntDoubleY`. -/
@[simp, grind =]
theorem shortIntDoubleY_apply (A₂ A₄ : ℤ) (X Y : ℚ) :
    shortIntDoubleY A₂ A₄ X Y =
      -(shortIntDoubleSlope A₂ A₄ X Y * (shortIntDoubleX A₂ A₄ X Y - X) + Y) :=
  rfl

/-- The $X$-coordinate $((Y_1 - Y_2)/(X_1 - X_2))^2 - A_2 - X_1 - X_2$ of $(X_1, Y_1) + (X_2, Y_2)$
on `shortIntCurve A₂ A₄ A₆` when $X_1 \neq X_2$. -/
def shortIntAddX (A₂ : ℤ) (X₁ Y₁ X₂ Y₂ : ℚ) : ℚ :=
  ((Y₁ - Y₂) / (X₁ - X₂)) ^ 2 - (A₂ : ℚ) - X₁ - X₂

/-- Definitional unfolding of `WeierstrassCurve.shortIntAddX`. -/
theorem shortIntAddX_def (A₂ : ℤ) (X₁ Y₁ X₂ Y₂ : ℚ) :
    shortIntAddX A₂ X₁ Y₁ X₂ Y₂ = ((Y₁ - Y₂) / (X₁ - X₂)) ^ 2 - (A₂ : ℚ) - X₁ - X₂ :=
  rfl

/-- Simplification lemma evaluating `WeierstrassCurve.shortIntAddX`. -/
@[simp, grind =]
theorem shortIntAddX_apply (A₂ : ℤ) (X₁ Y₁ X₂ Y₂ : ℚ) :
    shortIntAddX A₂ X₁ Y₁ X₂ Y₂ = ((Y₁ - Y₂) / (X₁ - X₂)) ^ 2 - (A₂ : ℚ) - X₁ - X₂ :=
  rfl

/-- The $Y$-coordinate of $(X_1, Y_1) + (X_2, Y_2)$ on `shortIntCurve A₂ A₄ A₆` when
$X_1 \neq X_2$. -/
def shortIntAddY (A₂ : ℤ) (X₁ Y₁ X₂ Y₂ : ℚ) : ℚ :=
  -(((Y₁ - Y₂) / (X₁ - X₂)) * (shortIntAddX A₂ X₁ Y₁ X₂ Y₂ - X₁) + Y₁)

/-- Definitional unfolding of `WeierstrassCurve.shortIntAddY`. -/
theorem shortIntAddY_def (A₂ : ℤ) (X₁ Y₁ X₂ Y₂ : ℚ) :
    shortIntAddY A₂ X₁ Y₁ X₂ Y₂ =
      -(((Y₁ - Y₂) / (X₁ - X₂)) * (shortIntAddX A₂ X₁ Y₁ X₂ Y₂ - X₁) + Y₁) :=
  rfl

/-- Simplification lemma evaluating `WeierstrassCurve.shortIntAddY`. -/
@[simp, grind =]
theorem shortIntAddY_apply (A₂ : ℤ) (X₁ Y₁ X₂ Y₂ : ℚ) :
    shortIntAddY A₂ X₁ Y₁ X₂ Y₂ =
      -(((Y₁ - Y₂) / (X₁ - X₂)) * (shortIntAddX A₂ X₁ Y₁ X₂ Y₂ - X₁) + Y₁) :=
  rfl

/-- Explicit point-doubling formula on `(shortIntCurve A₂ A₄ A₆).baseChange ℚ` when $Y \neq 0$. -/
theorem two_nsmul_shortIntCurve_some {A₂ A₄ A₆ : ℤ} {X Y : ℚ}
    (hns : ((shortIntCurve A₂ A₄ A₆).baseChange ℚ).toAffine.Nonsingular X Y) (hY : Y ≠ 0) :
    ∃ hns₂ : ((shortIntCurve A₂ A₄ A₆).baseChange ℚ).toAffine.Nonsingular
        (shortIntDoubleX A₂ A₄ X Y) (shortIntDoubleY A₂ A₄ X Y),
      (2 : ℕ) • (Affine.Point.some X Y hns :
          ((shortIntCurve A₂ A₄ A₆).baseChange ℚ).toAffine.Point) =
        Affine.Point.some (shortIntDoubleX A₂ A₄ X Y) (shortIntDoubleY A₂ A₄ X Y) hns₂ := by
  set W₀ := (shortIntCurve A₂ A₄ A₆).baseChange ℚ
  have hneg : Y ≠ W₀.toAffine.negY X Y := by
    rw [W₀.toAffine.negY_of_isCharNeTwoNF]
    intro h
    apply hY
    linarith
  have hsl : W₀.toAffine.slope X X Y Y = shortIntDoubleSlope A₂ A₄ X Y := by
    rw [Affine.slope_of_Y_ne rfl hneg, W₀.toAffine.negY_of_isCharNeTwoNF]
    simp only [W₀, baseChange, map_a₁, map_a₂, map_a₄, shortIntCurve_a₁, shortIntCurve_a₂,
      shortIntCurve_a₄, map_zero, eq_intCast, shortIntDoubleSlope_apply]
    ring
  have haddX : W₀.toAffine.addX X X (W₀.toAffine.slope X X Y Y) = shortIntDoubleX A₂ A₄ X Y := by
    rw [hsl]
    simp only [Affine.addX, W₀, baseChange, map_a₁, map_a₂, shortIntCurve_a₁, shortIntCurve_a₂,
      map_zero, eq_intCast, shortIntDoubleX_apply]
    ring
  have haddY : W₀.toAffine.addY X X Y (W₀.toAffine.slope X X Y Y) = shortIntDoubleY A₂ A₄ X Y := by
    rw [Affine.addY, W₀.toAffine.negY_of_isCharNeTwoNF, Affine.negAddY, haddX, hsl,
      shortIntDoubleY_apply]
  have hns_add : W₀.toAffine.Nonsingular (W₀.toAffine.addX X X (W₀.toAffine.slope X X Y Y))
      (W₀.toAffine.addY X X Y (W₀.toAffine.slope X X Y Y)) :=
    Affine.nonsingular_add hns hns fun hxy ↦ hneg hxy.2
  have hns₂ : W₀.toAffine.Nonsingular (shortIntDoubleX A₂ A₄ X Y) (shortIntDoubleY A₂ A₄ X Y) :=
    haddX ▸ haddY ▸ hns_add
  refine ⟨hns₂, ?_⟩
  rw [two_nsmul, Affine.Point.add_self_of_Y_ne hneg, Affine.Point.some.injEq]
  exact ⟨haddX, haddY⟩

/-- Explicit chord-addition formula on `(shortIntCurve A₂ A₄ A₆).baseChange ℚ` when
$X_1 \neq X_2$. -/
theorem add_shortIntCurve_some_of_ne {A₂ A₄ A₆ : ℤ} {X₁ Y₁ X₂ Y₂ : ℚ}
    (hns₁ : ((shortIntCurve A₂ A₄ A₆).baseChange ℚ).toAffine.Nonsingular X₁ Y₁)
    (hns₂ : ((shortIntCurve A₂ A₄ A₆).baseChange ℚ).toAffine.Nonsingular X₂ Y₂)
    (hX : X₁ ≠ X₂) :
    ∃ hns₁₂ : ((shortIntCurve A₂ A₄ A₆).baseChange ℚ).toAffine.Nonsingular
        (shortIntAddX A₂ X₁ Y₁ X₂ Y₂) (shortIntAddY A₂ X₁ Y₁ X₂ Y₂),
      (Affine.Point.some X₁ Y₁ hns₁ :
          ((shortIntCurve A₂ A₄ A₆).baseChange ℚ).toAffine.Point) +
        Affine.Point.some X₂ Y₂ hns₂ =
        Affine.Point.some (shortIntAddX A₂ X₁ Y₁ X₂ Y₂) (shortIntAddY A₂ X₁ Y₁ X₂ Y₂) hns₁₂ := by
  set W₀ := (shortIntCurve A₂ A₄ A₆).baseChange ℚ
  have hsl : W₀.toAffine.slope X₁ X₂ Y₁ Y₂ = (Y₁ - Y₂) / (X₁ - X₂) :=
    Affine.slope_of_X_ne hX
  have haddX : W₀.toAffine.addX X₁ X₂ (W₀.toAffine.slope X₁ X₂ Y₁ Y₂) =
      shortIntAddX A₂ X₁ Y₁ X₂ Y₂ := by
    rw [hsl]
    simp only [Affine.addX, W₀, baseChange, map_a₁, map_a₂, shortIntCurve_a₁, shortIntCurve_a₂,
      map_zero, eq_intCast, shortIntAddX_apply]
    ring
  have haddY : W₀.toAffine.addY X₁ X₂ Y₁ (W₀.toAffine.slope X₁ X₂ Y₁ Y₂) =
      shortIntAddY A₂ X₁ Y₁ X₂ Y₂ := by
    rw [Affine.addY, W₀.toAffine.negY_of_isCharNeTwoNF, Affine.negAddY, haddX, hsl,
      shortIntAddY_apply]
  have hns_add : W₀.toAffine.Nonsingular (W₀.toAffine.addX X₁ X₂ (W₀.toAffine.slope X₁ X₂ Y₁ Y₂))
      (W₀.toAffine.addY X₁ X₂ Y₁ (W₀.toAffine.slope X₁ X₂ Y₁ Y₂)) :=
    Affine.nonsingular_add hns₁ hns₂ fun hxy ↦ hX hxy.1
  have hns₁₂ : W₀.toAffine.Nonsingular (shortIntAddX A₂ X₁ Y₁ X₂ Y₂)
      (shortIntAddY A₂ X₁ Y₁ X₂ Y₂) :=
    haddX ▸ haddY ▸ hns_add
  refine ⟨hns₁₂, ?_⟩
  rw [Affine.Point.add_of_X_ne hX, Affine.Point.some.injEq]
  exact ⟨haddX, haddY⟩

/-- Shared helper constructing nonsingularity on `W` and `(shortIntCurve A₂ A₄ A₆).baseChange ℚ`
from a rational solution `y ^ 2 = x ^ 3 + W.a₂ * x ^ 2 + W.a₄ * x + W.a₆`. -/
private lemma nonsingular_pair_of_scale_shortIntCurve {W : WeierstrassCurve ℚ}
    (ha₁ : W.a₁ = 0) (ha₃ : W.a₃ = 0) {u : ℚ} (hu : u ≠ 0) {A₂ A₄ A₆ : ℤ}
    (ha₂ : u ^ 2 * W.a₂ = A₂) (ha₄ : u ^ 4 * W.a₄ = A₄) (ha₆ : u ^ 6 * W.a₆ = A₆)
    (hΔ : A₂ ^ 2 * A₄ ^ 2 - 4 * A₄ ^ 3 - 4 * A₂ ^ 3 * A₆ - 27 * A₆ ^ 2 +
      18 * A₂ * A₄ * A₆ ≠ 0)
    {x y : ℚ} (hxy : y ^ 2 = x ^ 3 + W.a₂ * x ^ 2 + W.a₄ * x + W.a₆) :
    W.toAffine.Nonsingular x y ∧
      ((shortIntCurve A₂ A₄ A₆).baseChange ℚ).toAffine.Nonsingular
        (u ^ 2 * x) (u ^ 3 * y) := by
  have : W.IsElliptic := isElliptic_of_scale_shortIntCurve ha₁ ha₃ hu ha₂ ha₄ ha₆ hΔ
  have : ((shortIntCurve A₂ A₄ A₆).baseChange ℚ).IsElliptic :=
    isElliptic_baseChange_shortIntCurve_of_discr_ne_zero hΔ
  have heqW : W.toAffine.Equation x y := by
    rw [Affine.equation_iff, ha₁, ha₃]
    linear_combination hxy
  have heqW₀ : ((shortIntCurve A₂ A₄ A₆).baseChange ℚ).toAffine.Equation
      (u ^ 2 * x) (u ^ 3 * y) := by
    rw [Affine.equation_iff]
    simp only [baseChange, map_a₁, map_a₂, map_a₃, map_a₄, map_a₆, shortIntCurve_a₁,
      shortIntCurve_a₂, shortIntCurve_a₃, shortIntCurve_a₄, shortIntCurve_a₆, map_zero, eq_intCast]
    linear_combination u ^ 6 * hxy + x ^ 2 * u ^ 4 * ha₂ + x * u ^ 2 * ha₄ + ha₆
  exact ⟨Affine.equation_iff_nonsingular.mp heqW, Affine.equation_iff_nonsingular.mp heqW₀⟩

/-- Shared helper transporting infinite order of a scaled point `Q` on
`(shortIntCurve A₂ A₄ A₆).baseChange ℚ` back to `W`. -/
private lemma finish_rank_one_of_scale_shortInt {W : WeierstrassCurve ℚ}
    (ha₁ : W.a₁ = 0) (ha₃ : W.a₃ = 0) {u : ℚ} (hu : u ≠ 0) {A₂ A₄ A₆ : ℤ}
    (ha₂ : u ^ 2 * W.a₂ = A₂) (ha₄ : u ^ 4 * W.a₄ = A₄) (ha₆ : u ^ 6 * W.a₆ = A₆)
    (hΔ : A₂ ^ 2 * A₄ ^ 2 - 4 * A₄ ^ 3 - 4 * A₂ ^ 3 * A₆ - 27 * A₆ ^ 2 +
      18 * A₂ * A₄ * A₆ ≠ 0)
    {x y : ℚ} (hnsW : W.toAffine.Nonsingular x y)
    (hnsW₀ : ((shortIntCurve A₂ A₄ A₆).baseChange ℚ).toAffine.Nonsingular
      (u ^ 2 * x) (u ^ 3 * y))
    (hQ_inf : ¬ IsOfFinAddOrder (Affine.Point.some (u ^ 2 * x) (u ^ 3 * y) hnsW₀)) :
    W.IsElliptic ∧ W.toAffine.Nonsingular x y ∧
      (∀ hns : W.toAffine.Nonsingular x y, ¬ IsOfFinAddOrder (Affine.Point.some x y hns)) ∧
      1 ≤ Module.finrank ℤ W.toAffine.Point := by
  have hEll : W.IsElliptic := isElliptic_of_scale_shortIntCurve ha₁ ha₃ hu ha₂ ha₄ ha₆ hΔ
  let e := scaleShortIntPointEquiv ha₁ ha₃ hu ha₂ ha₄ ha₆
  have hP_inf : ∀ hns : W.toAffine.Nonsingular x y,
      ¬ IsOfFinAddOrder (Affine.Point.some x y hns) := by
    intro hns htor
    apply hQ_inf
    rw [← scaleShortIntPointEquiv_some ha₁ ha₃ hu ha₂ ha₄ ha₆ hns hnsW₀]
    rw [isOfFinAddOrder_iff_nsmul_eq_zero] at htor ⊢
    obtain ⟨n, hn, hnP⟩ := htor
    exact ⟨n, hn, by rw [← map_nsmul, hnP, map_zero]⟩
  have hpos : 0 < Module.finrank ℤ W.toAffine.Point :=
    (finrank_point_pos_iff_exists_not_isOfFinAddOrder W).mpr
      ⟨Affine.Point.some x y hnsW, hP_inf hnsW⟩
  exact ⟨hEll, hnsW, hP_inf, Nat.succ_le_of_lt hpos⟩

/-- Rank-$\ge 1$ certificate (`m = 1`): if $W$ scales by $u \neq 0$ to `shortIntCurve A₂ A₄ A₆`
with nonzero cubic discriminant, $(x, y)$ lies on $W$, and $(u^2 x).\mathrm{den} \neq 1$, then $W$
is elliptic, $(x, y)$ has infinite additive order on $W(\mathbb{Q})$, and
`1 ≤ Module.finrank ℤ W.toAffine.Point`. -/
theorem one_le_finrank_of_scale_shortInt_m1 {W : WeierstrassCurve ℚ}
    (ha₁ : W.a₁ = 0) (ha₃ : W.a₃ = 0) {u : ℚ} (hu : u ≠ 0) {A₂ A₄ A₆ : ℤ}
    (ha₂ : u ^ 2 * W.a₂ = A₂) (ha₄ : u ^ 4 * W.a₄ = A₄) (ha₆ : u ^ 6 * W.a₆ = A₆)
    (hΔ : A₂ ^ 2 * A₄ ^ 2 - 4 * A₄ ^ 3 - 4 * A₂ ^ 3 * A₆ - 27 * A₆ ^ 2 +
      18 * A₂ * A₄ * A₆ ≠ 0)
    {x y : ℚ} (hxy : y ^ 2 = x ^ 3 + W.a₂ * x ^ 2 + W.a₄ * x + W.a₆)
    (hden : (u ^ 2 * x).den ≠ 1) :
    W.IsElliptic ∧ W.toAffine.Nonsingular x y ∧
      (∀ hns : W.toAffine.Nonsingular x y, ¬ IsOfFinAddOrder (Affine.Point.some x y hns)) ∧
      1 ≤ Module.finrank ℤ W.toAffine.Point := by
  obtain ⟨hnsW, hnsW₀⟩ :=
    nonsingular_pair_of_scale_shortIntCurve ha₁ ha₃ hu ha₂ ha₄ ha₆ hΔ hxy
  have hQ_inf := not_isOfFinAddOrder_of_den_ne_one (even_a₁_shortIntCurve A₂ A₄ A₆) hnsW₀ hden
  exact finish_rank_one_of_scale_shortInt ha₁ ha₃ hu ha₂ ha₄ ha₆ hΔ hnsW hnsW₀ hQ_inf

/-- Rank-$\ge 1$ certificate (`m = 2`): if $W$ scales by $u \neq 0$ to `shortIntCurve A₂ A₄ A₆`
with nonzero cubic discriminant, $(x, y)$ lies on $W$ with $y \neq 0$, and the doubled coordinate
`shortIntDoubleX A₂ A₄ (u ^ 2 * x) (u ^ 3 * y)` has denominator $\neq 1$, then $W$ is elliptic,
$(x, y)$ has infinite additive order on $W(\mathbb{Q})$, and
`1 ≤ Module.finrank ℤ W.toAffine.Point`. -/
theorem one_le_finrank_of_scale_shortInt_m2 {W : WeierstrassCurve ℚ}
    (ha₁ : W.a₁ = 0) (ha₃ : W.a₃ = 0) {u : ℚ} (hu : u ≠ 0) {A₂ A₄ A₆ : ℤ}
    (ha₂ : u ^ 2 * W.a₂ = A₂) (ha₄ : u ^ 4 * W.a₄ = A₄) (ha₆ : u ^ 6 * W.a₆ = A₆)
    (hΔ : A₂ ^ 2 * A₄ ^ 2 - 4 * A₄ ^ 3 - 4 * A₂ ^ 3 * A₆ - 27 * A₆ ^ 2 +
      18 * A₂ * A₄ * A₆ ≠ 0)
    {x y : ℚ} (hxy : y ^ 2 = x ^ 3 + W.a₂ * x ^ 2 + W.a₄ * x + W.a₆) (hy : y ≠ 0)
    (hden : (shortIntDoubleX A₂ A₄ (u ^ 2 * x) (u ^ 3 * y)).den ≠ 1) :
    W.IsElliptic ∧ W.toAffine.Nonsingular x y ∧
      (∀ hns : W.toAffine.Nonsingular x y, ¬ IsOfFinAddOrder (Affine.Point.some x y hns)) ∧
      1 ≤ Module.finrank ℤ W.toAffine.Point := by
  obtain ⟨hnsW, hnsW₀⟩ :=
    nonsingular_pair_of_scale_shortIntCurve ha₁ ha₃ hu ha₂ ha₄ ha₆ hΔ hxy
  have hY : u ^ 3 * y ≠ 0 := mul_ne_zero (pow_ne_zero 3 hu) hy
  obtain ⟨hns₂, hdbl⟩ := two_nsmul_shortIntCurve_some hnsW₀ hY
  have h2Q_inf : ¬ IsOfFinAddOrder ((2 : ℕ) • Affine.Point.some (u ^ 2 * x) (u ^ 3 * y) hnsW₀) := by
    rw [hdbl]
    exact not_isOfFinAddOrder_of_den_ne_one (even_a₁_shortIntCurve A₂ A₄ A₆) hns₂ hden
  exact finish_rank_one_of_scale_shortInt ha₁ ha₃ hu ha₂ ha₄ ha₆ hΔ hnsW hnsW₀
    (AddCommGroup.not_isOfFinAddOrder_of_nsmul h2Q_inf)

/-- Rank-$\ge 1$ certificate (`m = 4`): if $W$ scales by $u \neq 0$ to `shortIntCurve A₂ A₄ A₆`
with nonzero cubic discriminant, $(x, y)$ lies on $W$ with $y \neq 0$ and nonzero doubled
$Y$-coordinate, and the quadrupled $X$-coordinate on `shortIntCurve A₂ A₄ A₆` has denominator
$\neq 1$, then $W$ is elliptic, $(x, y)$ has infinite additive order on $W(\mathbb{Q})$, and
`1 ≤ Module.finrank ℤ W.toAffine.Point`. -/
theorem one_le_finrank_of_scale_shortInt_m4 {W : WeierstrassCurve ℚ}
    (ha₁ : W.a₁ = 0) (ha₃ : W.a₃ = 0) {u : ℚ} (hu : u ≠ 0) {A₂ A₄ A₆ : ℤ}
    (ha₂ : u ^ 2 * W.a₂ = A₂) (ha₄ : u ^ 4 * W.a₄ = A₄) (ha₆ : u ^ 6 * W.a₆ = A₆)
    (hΔ : A₂ ^ 2 * A₄ ^ 2 - 4 * A₄ ^ 3 - 4 * A₂ ^ 3 * A₆ - 27 * A₆ ^ 2 +
      18 * A₂ * A₄ * A₆ ≠ 0)
    {x y : ℚ} (hxy : y ^ 2 = x ^ 3 + W.a₂ * x ^ 2 + W.a₄ * x + W.a₆) (hy : y ≠ 0)
    (hy₂ : shortIntDoubleY A₂ A₄ (u ^ 2 * x) (u ^ 3 * y) ≠ 0)
    (hden : (shortIntDoubleX A₂ A₄
      (shortIntDoubleX A₂ A₄ (u ^ 2 * x) (u ^ 3 * y))
      (shortIntDoubleY A₂ A₄ (u ^ 2 * x) (u ^ 3 * y))).den ≠ 1) :
    W.IsElliptic ∧ W.toAffine.Nonsingular x y ∧
      (∀ hns : W.toAffine.Nonsingular x y, ¬ IsOfFinAddOrder (Affine.Point.some x y hns)) ∧
      1 ≤ Module.finrank ℤ W.toAffine.Point := by
  obtain ⟨hnsW, hnsW₀⟩ :=
    nonsingular_pair_of_scale_shortIntCurve ha₁ ha₃ hu ha₂ ha₄ ha₆ hΔ hxy
  have hY : u ^ 3 * y ≠ 0 := mul_ne_zero (pow_ne_zero 3 hu) hy
  obtain ⟨hns₂, hdbl₂⟩ := two_nsmul_shortIntCurve_some hnsW₀ hY
  obtain ⟨hns₄, hdbl₄⟩ := two_nsmul_shortIntCurve_some hns₂ hy₂
  have h4Q_inf : ¬ IsOfFinAddOrder
      ((2 : ℕ) • ((2 : ℕ) • Affine.Point.some (u ^ 2 * x) (u ^ 3 * y) hnsW₀)) := by
    rw [hdbl₂, hdbl₄]
    exact not_isOfFinAddOrder_of_den_ne_one (even_a₁_shortIntCurve A₂ A₄ A₆) hns₄ hden
  exact finish_rank_one_of_scale_shortInt ha₁ ha₃ hu ha₂ ha₄ ha₆ hΔ hnsW hnsW₀
    (AddCommGroup.not_isOfFinAddOrder_of_nsmul
      (AddCommGroup.not_isOfFinAddOrder_of_nsmul h4Q_inf))

end ShortModel

/-! ### 3. Rank-$\ge 2$ certificates via `ZMod q` `2`-torsion and `ZMod p` halving obstructions -/

section RankTwo

/-- Any nonzero $2$-torsion point on `(shortIntCurve A₂ A₄ A₆).baseChange ℚ` has $y = 0$ and an
integer $x$-coordinate $z \in \mathbb{Z}$ satisfying $z^3 + A_2 z^2 + A_4 z + A_6 = 0$. -/
private lemma exists_int_root_of_two_nsmul_eq_zero {A₂ A₄ A₆ : ℤ} {x y : ℚ}
    (hns : ((shortIntCurve A₂ A₄ A₆).baseChange ℚ).toAffine.Nonsingular x y)
    (hQ : (2 : ℕ) • (Affine.Point.some x y hns :
        ((shortIntCurve A₂ A₄ A₆).baseChange ℚ).toAffine.Point) = 0) :
    y = 0 ∧ ∃ z : ℤ, (z : ℚ) = x ∧ z ^ 3 + A₂ * z ^ 2 + A₄ * z + A₆ = 0 := by
  set W₀ := shortIntCurve A₂ A₄ A₆
  have hy_neg : y = (W₀.baseChange ℚ).toAffine.negY x y := by
    by_contra hne
    rw [two_nsmul, Affine.Point.add_self_of_Y_ne hne] at hQ
    exact Affine.Point.some_ne_zero _ hQ
  rw [(W₀.baseChange ℚ).toAffine.negY_of_isCharNeTwoNF] at hy_neg
  have hy0 : y = 0 := by linarith
  have htor : IsOfFinAddOrder (Affine.Point.some x y hns) :=
    isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨2, by decide, hQ⟩
  obtain ⟨⟨z, hz⟩, -⟩ :=
    PaperLib.WeierstrassCurve.isInteger_of_torsion_of_even_a₁
      (even_a₁_shortIntCurve A₂ A₄ A₆) hns htor
  have heq := hns.1
  rw [hy0, ← hz, Affine.equation_iff] at heq
  simp only [W₀, baseChange, map_a₁, map_a₂, map_a₃, map_a₄, map_a₆, shortIntCurve_a₁,
    shortIntCurve_a₂, shortIntCurve_a₃, shortIntCurve_a₄, shortIntCurve_a₆, map_zero,
    eq_intCast] at heq
  have hz_root : z ^ 3 + A₂ * z ^ 2 + A₄ * z + A₆ = 0 := by
    have hq : ((z ^ 3 + A₂ * z ^ 2 + A₄ * z + A₆ : ℤ) : ℚ) = 0 := by
      push_cast
      linear_combination -heq
    exact_mod_cast hq
  exact ⟨hy0, z, hz, hz_root⟩

/-- If $z^3 + A_2 z^2 + A_4 z + A_6$ has no root in `ZMod q`, then
`(shortIntCurve A₂ A₄ A₆).baseChange ℚ` has trivial rational $2$-torsion. -/
theorem two_nsmul_eq_zero_imp_zero_of_zmod_no_root {A₂ A₄ A₆ : ℤ}
    (q : ℕ)
    (hroot : ∀ z : ZMod q,
      z ^ 3 + (A₂ : ZMod q) * z ^ 2 + (A₄ : ZMod q) * z + (A₆ : ZMod q) ≠ 0) :
    ∀ Q : ((shortIntCurve A₂ A₄ A₆).baseChange ℚ).toAffine.Point,
      (2 : ℕ) • Q = 0 → Q = 0 := by
  rintro (_ | ⟨x, y, hns⟩) hQ
  · rfl
  · obtain ⟨-, z, -, hz_root⟩ := exists_int_root_of_two_nsmul_eq_zero hns hQ
    have hmod := congrArg (Int.cast : ℤ → ZMod q) hz_root
    push_cast at hmod
    exact absurd hmod (hroot (z : ZMod q))

/-- If $r_0 \in \mathbb{Z}$ is a root of $z^3 + A_2 z^2 + A_4 z + A_6 = 0$ whose quadratic cofactor
$z^2 + (A_2 + r_0) z + (r_0^2 + A_2 r_0 + A_4)$ has no root in `ZMod q`, then every rational
$2$-torsion point on `(shortIntCurve A₂ A₄ A₆).baseChange ℚ` is either `0` or $(r_0, 0)$. -/
theorem two_nsmul_eq_zero_imp_eq_zero_or_eq_of_zmod_cofactor_no_root {A₂ A₄ A₆ r₀ : ℤ}
    (hr₀ : r₀ ^ 3 + A₂ * r₀ ^ 2 + A₄ * r₀ + A₆ = 0)
    (hnsT : ((shortIntCurve A₂ A₄ A₆).baseChange ℚ).toAffine.Nonsingular (r₀ : ℚ) 0)
    (q : ℕ)
    (hcof : ∀ z : ZMod q,
      z ^ 2 + ((A₂ + r₀ : ℤ) : ZMod q) * z +
        ((r₀ ^ 2 + A₂ * r₀ + A₄ : ℤ) : ZMod q) ≠ 0) :
    ∀ Q : ((shortIntCurve A₂ A₄ A₆).baseChange ℚ).toAffine.Point,
      (2 : ℕ) • Q = 0 → Q = 0 ∨ Q = Affine.Point.some (r₀ : ℚ) 0 hnsT := by
  rintro (_ | ⟨x, y, hns⟩) hQ
  · exact Or.inl rfl
  · obtain ⟨hy0, z, hz, hz_root⟩ := exists_int_root_of_two_nsmul_eq_zero hns hQ
    have hfac : (z - r₀) * (z ^ 2 + (A₂ + r₀) * z + (r₀ ^ 2 + A₂ * r₀ + A₄)) = 0 := by
      linear_combination hz_root - hr₀
    have hcof_ne : z ^ 2 + (A₂ + r₀) * z + (r₀ ^ 2 + A₂ * r₀ + A₄) ≠ 0 := by
      intro hzero
      have hmod := congrArg (Int.cast : ℤ → ZMod q) hzero
      push_cast at hmod
      apply hcof (z : ZMod q)
      push_cast
      exact hmod
    have hzr₀ : z = r₀ := sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_right hcof_ne)
    refine Or.inr ?_
    rw [Affine.Point.some.injEq]
    exact ⟨by rw [← hz, hzr₀], hy0⟩

/-- Decidable modulo-$p$ obstruction predicate certifying that an affine point on
`shortIntCurve A₂ A₄ A₆` with reduced $x$-coordinate `x_num / x_den` (`p ∤ x_den`) is not divisible
by $2$ in $W_0(\mathbb{Q})$. -/
def modPNoHalving (A₂ A₄ A₆ : ℤ) (p : ℕ) (x_num : ℤ) (x_den : ℕ) : Prop :=
  let xbar : ZMod p := (x_num : ZMod p) * ((x_den : ZMod p))⁻¹
  ∀ ξ : ZMod p,
    let L2 : ZMod p := (A₂ : ZMod p) + xbar + 2 * ξ
    let M2 : ZMod p := (A₆ : ZMod p) + ξ ^ 2 * xbar
    ¬ (4 * L2 * M2 = ((A₄ : ZMod p) - ξ ^ 2 - 2 * ξ * xbar) ^ 2 ∧
      (L2 = 0 ∨ L2 ^ ((p - 1) / 2) = 1) ∧
      (M2 = 0 ∨ M2 ^ ((p - 1) / 2) = 1))

/-- Definitional unfolding of `WeierstrassCurve.modPNoHalving`. -/
theorem modPNoHalving_def (A₂ A₄ A₆ : ℤ) (p : ℕ) (x_num : ℤ) (x_den : ℕ) :
    modPNoHalving A₂ A₄ A₆ p x_num x_den =
      (let xbar : ZMod p := (x_num : ZMod p) * ((x_den : ZMod p))⁻¹
      ∀ ξ : ZMod p,
        let L2 : ZMod p := (A₂ : ZMod p) + xbar + 2 * ξ
        let M2 : ZMod p := (A₆ : ZMod p) + ξ ^ 2 * xbar
        ¬ (4 * L2 * M2 = ((A₄ : ZMod p) - ξ ^ 2 - 2 * ξ * xbar) ^ 2 ∧
          (L2 = 0 ∨ L2 ^ ((p - 1) / 2) = 1) ∧
          (M2 = 0 ∨ M2 ^ ((p - 1) / 2) = 1))) :=
  rfl

/-- `modPNoHalving` is decidable for every nonzero modulus `p`. -/
instance instDecidableModPNoHalving (A₂ A₄ A₆ : ℤ) (p : ℕ) [NeZero p]
    (x_num : ℤ) (x_den : ℕ) : Decidable (modPNoHalving A₂ A₄ A₆ p x_num x_den) := by
  rw [modPNoHalving_def]
  infer_instance

/-- Helper ruling out `p ∣ r.den` whenever `B * r.num ^ k` (`p ∤ B`) is divisible by `r.den`. -/
private lemma not_prime_dvd_den_of_dvd_mul_pow {p : ℕ} (hp : p.Prime) {r : ℚ} {B : ℕ}
    (hB : ¬ p ∣ B) {k : ℕ} (hdvd : (r.den : ℤ) ∣ (B : ℤ) * r.num ^ k) :
    ¬ p ∣ r.den := by
  intro hpr
  have hp_int : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hpr_int : (p : ℤ) ∣ (r.den : ℤ) := Int.natCast_dvd_natCast.mpr hpr
  have hpB_int : ¬ (p : ℤ) ∣ (B : ℤ) := mt Int.natCast_dvd_natCast.mp hB
  have hprod : (p : ℤ) ∣ (B : ℤ) * r.num ^ k := dvd_trans hpr_int hdvd
  have hp_num_int : (p : ℤ) ∣ r.num :=
    hp_int.dvd_of_dvd_pow ((hp_int.dvd_or_dvd hprod).resolve_left hpB_int)
  have hp_num : p ∣ r.num.natAbs := Int.natCast_dvd.mp hp_num_int
  exact hp.not_dvd_one (r.reduced.gcd_eq_one ▸ Nat.dvd_gcd hp_num hpr)

/-- Euler's criterion forward direction in `ZMod p` for an odd prime `p`: every square `s ^ 2`
satisfies `s ^ 2 = 0 ∨ (s ^ 2) ^ ((p - 1) / 2) = 1`. -/
private lemma sq_eq_zero_or_euler_pow_eq_one {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (s : ZMod p) : s ^ 2 = 0 ∨ (s ^ 2) ^ ((p - 1) / 2) = 1 := by
  have : Fact p.Prime := ⟨hp⟩
  by_cases hs : s = 0
  · exact Or.inl (by rw [hs, zero_pow two_ne_zero])
  · refine Or.inr ?_
    have hodd : p % 2 = 1 := by
      rcases hp.eq_two_or_odd with rfl | hodd
      · exact absurd rfl hp2
      · exact hodd
    have hexp : 2 * ((p - 1) / 2) = p - 1 := by omega
    rw [← pow_mul, hexp]
    exact ZMod.pow_card_sub_one_eq_one hs

/-- Modulo-$p$ halving obstruction on `shortIntCurve A₂ A₄ A₆`: for an odd prime $p$ not dividing
`x.den`, if `modPNoHalving A₂ A₄ A₆ p x.num x.den` holds, then `(x, y)` does not lie in
`2 • W₀(ℚ)`. -/
theorem not_mem_range_two_nsmul_of_zmod_obstruction {A₂ A₄ A₆ : ℤ}
    [((shortIntCurve A₂ A₄ A₆).baseChange ℚ).IsElliptic]
    {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) {x y : ℚ}
    (hns : ((shortIntCurve A₂ A₄ A₆).baseChange ℚ).toAffine.Nonsingular x y)
    (hx_den : ¬ p ∣ x.den) (hmod : modPNoHalving A₂ A₄ A₆ p x.num x.den) :
    Affine.Point.some x y hns ∉
      Set.range ((2 : ℕ) • · :
        ((shortIntCurve A₂ A₄ A₆).baseChange ℚ).toAffine.Point → _) := by
  rintro ⟨P, hP⟩
  have h2smul : ∃ P₀, Affine.Point.some x y hns = 2 • P₀ := ⟨P, hP.symm⟩
  obtain ⟨ξ, l, m, H⟩ :=
    ((shortIntCurve A₂ A₄ A₆ |>.baseChange ℚ).toAffine.exists_eq_two_smul_iff hns).mp h2smul
  have H0 := congrArg (Polynomial.eval 0) H
  have H1 := congrArg (Polynomial.eval 1) H
  have Hm1 := congrArg (Polynomial.eval (-1)) H
  simp only [eval_mul, eval_pow, eval_sub, eval_add, eval_X, eval_C, baseChange,
    map_a₂, map_a₄, map_a₆, shortIntCurve_a₂, shortIntCurve_a₄, shortIntCurve_a₆,
    eq_intCast] at H0 H1 Hm1
  have hE3 : m ^ 2 = (A₆ : ℚ) + ξ ^ 2 * x := by linear_combination H0
  have hE2 : 2 * l * m = (A₄ : ℚ) - ξ ^ 2 - 2 * ξ * x := by linear_combination (H1 - Hm1) / 2
  have hE1 : l ^ 2 = (A₂ : ℚ) + x + 2 * ξ := by linear_combination (H1 + Hm1 - 2 * H0) / 2
  have hquart : ξ ^ 4 - 4 * x * ξ ^ 3 - (2 * (A₄ : ℚ) + 4 * (A₂ : ℚ) * x) * ξ ^ 2 -
      (4 * (A₄ : ℚ) * x + 8 * (A₆ : ℚ)) * ξ +
      ((A₄ : ℚ) ^ 2 - 4 * (A₂ : ℚ) * (A₆ : ℚ) - 4 * (A₆ : ℚ) * x) = 0 := by
    linear_combination 4 * ((A₆ : ℚ) + ξ ^ 2 * x) * hE1 + 4 * l ^ 2 * hE3 -
      (2 * l * m + (A₄ : ℚ) - ξ ^ 2 - 2 * ξ * x) * hE2
  have hdx_ne : (x.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr x.den_nz
  have hdξ_ne : (ξ.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr ξ.den_nz
  have hdl_ne : (l.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr l.den_nz
  have hdm_ne : (m.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr m.den_nz
  have hξ_int : (x.den : ℤ) * ξ.num ^ 4 = (ξ.den : ℤ) *
      (4 * x.num * ξ.num ^ 3 + (2 * A₄ * x.den + 4 * A₂ * x.num) * ξ.num ^ 2 * ξ.den +
        (4 * A₄ * x.num + 8 * A₆ * x.den) * ξ.num * ξ.den ^ 2 -
        (A₄ ^ 2 * x.den - 4 * A₂ * A₆ * x.den - 4 * A₆ * x.num) * ξ.den ^ 3) := by
    have hq : ((x.den : ℤ) * ξ.num ^ 4 : ℚ) = ((ξ.den : ℤ) *
        (4 * x.num * ξ.num ^ 3 + (2 * A₄ * x.den + 4 * A₂ * x.num) * ξ.num ^ 2 * ξ.den +
          (4 * A₄ * x.num + 8 * A₆ * x.den) * ξ.num * ξ.den ^ 2 -
          (A₄ ^ 2 * x.den - 4 * A₂ * A₆ * x.den - 4 * A₆ * x.num) * ξ.den ^ 3) : ℚ) := by
      have hsub := hquart
      rw [← Rat.num_div_den x, ← Rat.num_div_den ξ] at hsub
      field_simp at hsub
      push_cast
      linear_combination hsub
    exact_mod_cast hq
  have hξ_den : ¬ p ∣ ξ.den :=
    not_prime_dvd_den_of_dvd_mul_pow hp hx_den ⟨_, hξ_int⟩
  have hl_int : ((x.den * ξ.den : ℕ) : ℤ) * l.num ^ 2 = (l.den : ℤ) ^ 2 *
      (A₂ * x.den * ξ.den + x.num * ξ.den + 2 * ξ.num * x.den) := by
    have hq : (((x.den * ξ.den : ℕ) : ℤ) * l.num ^ 2 : ℚ) = ((l.den : ℤ) ^ 2 *
        (A₂ * x.den * ξ.den + x.num * ξ.den + 2 * ξ.num * x.den) : ℚ) := by
      have hsub := hE1
      rw [← Rat.num_div_den x, ← Rat.num_div_den ξ, ← Rat.num_div_den l] at hsub
      field_simp at hsub
      push_cast
      linear_combination hsub
    exact_mod_cast hq
  have hdxξ : ¬ p ∣ x.den * ξ.den := fun hdvd ↦
    (hp.dvd_or_dvd hdvd).elim hx_den hξ_den
  have hl_den : ¬ p ∣ l.den :=
    not_prime_dvd_den_of_dvd_mul_pow (k := 2) hp hdxξ
      ⟨(l.den : ℤ) * (A₂ * x.den * ξ.den + x.num * ξ.den + 2 * ξ.num * x.den),
        by linear_combination hl_int⟩
  have hm_int : ((x.den * ξ.den ^ 2 : ℕ) : ℤ) * m.num ^ 2 = (m.den : ℤ) ^ 2 *
      (A₆ * x.den * ξ.den ^ 2 + ξ.num ^ 2 * x.num) := by
    have hq : (((x.den * ξ.den ^ 2 : ℕ) : ℤ) * m.num ^ 2 : ℚ) = ((m.den : ℤ) ^ 2 *
        (A₆ * x.den * ξ.den ^ 2 + ξ.num ^ 2 * x.num) : ℚ) := by
      have hsub := hE3
      rw [← Rat.num_div_den x, ← Rat.num_div_den ξ, ← Rat.num_div_den m] at hsub
      field_simp at hsub
      push_cast
      linear_combination hsub
    exact_mod_cast hq
  have hdxξ2 : ¬ p ∣ x.den * ξ.den ^ 2 := fun hdvd ↦
    (hp.dvd_or_dvd hdvd).elim hx_den fun hd2 ↦ hξ_den (hp.dvd_of_dvd_pow hd2)
  have hm_den : ¬ p ∣ m.den :=
    not_prime_dvd_den_of_dvd_mul_pow (k := 2) hp hdxξ2
      ⟨(m.den : ℤ) * (A₆ * x.den * ξ.den ^ 2 + ξ.num ^ 2 * x.num),
        by linear_combination hm_int⟩
  have hlm_int : 2 * l.num * m.num * ξ.den ^ 2 * x.den = l.den * m.den *
      (A₄ * ξ.den ^ 2 * x.den - ξ.num ^ 2 * x.den - 2 * ξ.num * ξ.den * x.num) := by
    have hq : (2 * l.num * m.num * ξ.den ^ 2 * x.den : ℚ) = (l.den * m.den *
        (A₄ * ξ.den ^ 2 * x.den - ξ.num ^ 2 * x.den - 2 * ξ.num * ξ.den * x.num) : ℚ) := by
      have hsub := hE2
      rw [← Rat.num_div_den x, ← Rat.num_div_den ξ, ← Rat.num_div_den l,
        ← Rat.num_div_den m] at hsub
      field_simp at hsub
      linear_combination hsub
    exact_mod_cast hq
  have : Fact p.Prime := ⟨hp⟩
  have hx_zmod : (x.den : ZMod p) ≠ 0 := (ZMod.natCast_eq_zero_iff x.den p).not.mpr hx_den
  have hξ_zmod : (ξ.den : ZMod p) ≠ 0 := (ZMod.natCast_eq_zero_iff ξ.den p).not.mpr hξ_den
  have hl_zmod : (l.den : ZMod p) ≠ 0 := (ZMod.natCast_eq_zero_iff l.den p).not.mpr hl_den
  have hm_zmod : (m.den : ZMod p) ≠ 0 := (ZMod.natCast_eq_zero_iff m.den p).not.mpr hm_den
  set xbar : ZMod p := (x.num : ZMod p) * ((x.den : ZMod p))⁻¹
  set ξbar : ZMod p := (ξ.num : ZMod p) * ((ξ.den : ZMod p))⁻¹
  set lbar : ZMod p := (l.num : ZMod p) * ((l.den : ZMod p))⁻¹
  set mbar : ZMod p := (m.num : ZMod p) * ((m.den : ZMod p))⁻¹
  have hl2_bar : lbar ^ 2 = (A₂ : ZMod p) + xbar + 2 * ξbar := by
    have hc := congrArg (Int.cast : ℤ → ZMod p) hl_int
    push_cast at hc
    dsimp only [lbar, xbar, ξbar]
    field_simp
    linear_combination hc
  have hm2_bar : mbar ^ 2 = (A₆ : ZMod p) + ξbar ^ 2 * xbar := by
    have hc := congrArg (Int.cast : ℤ → ZMod p) hm_int
    push_cast at hc
    dsimp only [mbar, xbar, ξbar]
    field_simp
    linear_combination hc
  have hlm_bar : 2 * lbar * mbar = (A₄ : ZMod p) - ξbar ^ 2 - 2 * ξbar * xbar := by
    have hc := congrArg (Int.cast : ℤ → ZMod p) hlm_int
    push_cast at hc
    dsimp only [lbar, mbar, xbar, ξbar]
    field_simp
    linear_combination hc
  apply hmod ξbar
  refine ⟨?_, ?_, ?_⟩
  · change 4 * ((A₂ : ZMod p) + xbar + 2 * ξbar) * ((A₆ : ZMod p) + ξbar ^ 2 * xbar) =
      ((A₄ : ZMod p) - ξbar ^ 2 - 2 * ξbar * xbar) ^ 2
    rw [← hl2_bar, ← hm2_bar, ← hlm_bar]
    ring
  · change ((A₂ : ZMod p) + xbar + 2 * ξbar) = 0 ∨
      ((A₂ : ZMod p) + xbar + 2 * ξbar) ^ ((p - 1) / 2) = 1
    rw [← hl2_bar]
    exact sq_eq_zero_or_euler_pow_eq_one hp hp2 lbar
  · change ((A₆ : ZMod p) + ξbar ^ 2 * xbar) = 0 ∨
      ((A₆ : ZMod p) + ξbar ^ 2 * xbar) ^ ((p - 1) / 2) = 1
    rw [← hm2_bar]
    exact sq_eq_zero_or_euler_pow_eq_one hp hp2 mbar

/-- Coordinate-presentation variant of `not_mem_range_two_nsmul_of_zmod_obstruction` accepting any
integer/natural pair `(n, d)` with `(d : ℚ) * x = n` and `¬ p ∣ d`, avoiding rational GCD
reduction inside `decide`. -/
theorem not_mem_range_two_nsmul_of_zmod_obstruction_rat {A₂ A₄ A₆ : ℤ}
    [((shortIntCurve A₂ A₄ A₆).baseChange ℚ).IsElliptic]
    {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) {x y : ℚ}
    (hns : ((shortIntCurve A₂ A₄ A₆).baseChange ℚ).toAffine.Nonsingular x y)
    {n : ℤ} {d : ℕ} (hnd : (d : ℚ) * x = n) (hd : ¬ p ∣ d)
    (hmod : modPNoHalving A₂ A₄ A₆ p n d) :
    Affine.Point.some x y hns ∉
      Set.range ((2 : ℕ) • · :
        ((shortIntCurve A₂ A₄ A₆).baseChange ℚ).toAffine.Point → _) := by
  have hrel_int : (d : ℤ) * x.num = n * (x.den : ℤ) := by
    have hdx_ne : (x.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr x.den_nz
    have hq : ((d : ℤ) * x.num : ℚ) = (n * (x.den : ℤ) : ℚ) := by
      have hsub := hnd
      rw [← Rat.num_div_den x] at hsub
      field_simp at hsub
      push_cast
      linear_combination hsub
    exact_mod_cast hq
  have hx_den : ¬ p ∣ x.den := by
    intro hpx
    have hp_int : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
    have hpx_int : (p : ℤ) ∣ (x.den : ℤ) := Int.natCast_dvd_natCast.mpr hpx
    have hpd_int : ¬ (p : ℤ) ∣ (d : ℤ) := mt Int.natCast_dvd_natCast.mp hd
    have hdvd_lhs : (p : ℤ) ∣ (d : ℤ) * x.num := hrel_int.symm ▸ dvd_mul_of_dvd_right hpx_int n
    have hp_num : p ∣ x.num.natAbs :=
      Int.natCast_dvd.mp ((hp_int.dvd_or_dvd hdvd_lhs).resolve_left hpd_int)
    exact hp.not_dvd_one (x.reduced.gcd_eq_one ▸ Nat.dvd_gcd hp_num hpx)
  have : Fact p.Prime := ⟨hp⟩
  have hd_zmod : (d : ZMod p) ≠ 0 := (ZMod.natCast_eq_zero_iff d p).not.mpr hd
  have hx_zmod : (x.den : ZMod p) ≠ 0 := (ZMod.natCast_eq_zero_iff x.den p).not.mpr hx_den
  have hxbar_eq : (x.num : ZMod p) * ((x.den : ZMod p))⁻¹ =
      (n : ZMod p) * ((d : ZMod p))⁻¹ := by
    have hc := congrArg (Int.cast : ℤ → ZMod p) hrel_int
    push_cast at hc
    field_simp
    linear_combination hc
  have hmod' : modPNoHalving A₂ A₄ A₆ p x.num x.den := by
    rw [modPNoHalving_def, hxbar_eq, ← modPNoHalving_def]
    exact hmod
  exact not_mem_range_two_nsmul_of_zmod_obstruction hp hp2 hns hx_den hmod'

/-- Shared helper transporting $\mathbb{Z}$-linear independence of a pair of scaled points on
`(shortIntCurve A₂ A₄ A₆).baseChange ℚ` back to `W` and deducing `2 ≤ Module.finrank ℤ`. -/
private lemma finish_rank_two_of_scale_shortInt {W : WeierstrassCurve ℚ}
    (ha₁ : W.a₁ = 0) (ha₃ : W.a₃ = 0) {u : ℚ} (hu : u ≠ 0) {A₂ A₄ A₆ : ℤ}
    (ha₂ : u ^ 2 * W.a₂ = A₂) (ha₄ : u ^ 4 * W.a₄ = A₄) (ha₆ : u ^ 6 * W.a₆ = A₆)
    (hΔ : A₂ ^ 2 * A₄ ^ 2 - 4 * A₄ ^ 3 - 4 * A₂ ^ 3 * A₆ - 27 * A₆ ^ 2 +
      18 * A₂ * A₄ * A₆ ≠ 0)
    {x₁ y₁ x₂ y₂ : ℚ}
    (hnsW₁ : W.toAffine.Nonsingular x₁ y₁)
    (hnsW₂ : W.toAffine.Nonsingular x₂ y₂)
    (hnsW₀₁ : ((shortIntCurve A₂ A₄ A₆).baseChange ℚ).toAffine.Nonsingular
      (u ^ 2 * x₁) (u ^ 3 * y₁))
    (hnsW₀₂ : ((shortIntCurve A₂ A₄ A₆).baseChange ℚ).toAffine.Nonsingular
      (u ^ 2 * x₂) (u ^ 3 * y₂))
    (hliW₀ : LinearIndependent ℤ
      ![Affine.Point.some (u ^ 2 * x₁) (u ^ 3 * y₁) hnsW₀₁,
        Affine.Point.some (u ^ 2 * x₂) (u ^ 3 * y₂) hnsW₀₂]) :
    W.IsElliptic ∧ W.toAffine.Nonsingular x₁ y₁ ∧ W.toAffine.Nonsingular x₂ y₂ ∧
      (∀ (hns₁ : W.toAffine.Nonsingular x₁ y₁) (hns₂ : W.toAffine.Nonsingular x₂ y₂),
        LinearIndependent ℤ ![Affine.Point.some x₁ y₁ hns₁, Affine.Point.some x₂ y₂ hns₂]) ∧
      2 ≤ Module.finrank ℤ W.toAffine.Point := by
  have hEll : W.IsElliptic := isElliptic_of_scale_shortIntCurve ha₁ ha₃ hu ha₂ ha₄ ha₆ hΔ
  let e := scaleShortIntPointEquiv ha₁ ha₃ hu ha₂ ha₄ ha₆
  have hliW : ∀ (hns₁ : W.toAffine.Nonsingular x₁ y₁) (hns₂ : W.toAffine.Nonsingular x₂ y₂),
      LinearIndependent ℤ ![Affine.Point.some x₁ y₁ hns₁, Affine.Point.some x₂ y₂ hns₂] := by
    intro hns₁ hns₂
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have hg' : ∑ i : Fin 2, g i •
        ![Affine.Point.some (u ^ 2 * x₁) (u ^ 3 * y₁) hnsW₀₁,
          Affine.Point.some (u ^ 2 * x₂) (u ^ 3 * y₂) hnsW₀₂] i = 0 := by
      have hmap := congrArg e hg
      rw [map_zero, Fin.sum_univ_two, map_add, map_zsmul, map_zsmul] at hmap
      rw [Fin.sum_univ_two]
      simpa only [e, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        scaleShortIntPointEquiv_some ha₁ ha₃ hu ha₂ ha₄ ha₆ hns₁ hnsW₀₁,
        scaleShortIntPointEquiv_some ha₁ ha₃ hu ha₂ ha₄ ha₆ hns₂ hnsW₀₂] using hmap
    exact Fintype.linearIndependent_iff.mp hliW₀ g hg'
  have : Module.Finite ℤ W.toAffine.Point := Affine.moduleFinite_point_of_numberField
  have hrank : 2 ≤ Module.finrank ℤ W.toAffine.Point := by
    simpa only [Fintype.card_fin] using (hliW hnsW₁ hnsW₂).fintype_card_le_finrank
  exact ⟨hEll, hnsW₁, hnsW₂, hliW, hrank⟩

/-- Rank-$\ge 2$ scaling certificate (`2`-torsion-free case): if $W$ (`a₁ = a₃ = 0`) scales by
$u \neq 0$ to `shortIntCurve A₂ A₄ A₆` with nonzero cubic discriminant,
$z^3 + A_2 z^2 + A_4 z + A_6$ has no root in `ZMod q`, and two points $(x_1, y_1), (x_2, y_2)$ on
$W$ with $x_1 \neq x_2$ have scaled coordinates $Q_1, Q_2, Q_1 + Q_2$ obstructed from halving
modulo odd primes $p_1, p_2, p_{12}$, then $W$ is elliptic, $(x_1, y_1)$ and $(x_2, y_2)$ are
$\mathbb{Z}$-linearly independent on $W(\mathbb{Q})$, and `2 ≤ Module.finrank ℤ W.toAffine.Point`.
-/
theorem two_le_finrank_of_scale_shortInt {W : WeierstrassCurve ℚ}
    (ha₁ : W.a₁ = 0) (ha₃ : W.a₃ = 0) {u : ℚ} (hu : u ≠ 0) {A₂ A₄ A₆ : ℤ}
    (ha₂ : u ^ 2 * W.a₂ = A₂) (ha₄ : u ^ 4 * W.a₄ = A₄) (ha₆ : u ^ 6 * W.a₆ = A₆)
    (hΔ : A₂ ^ 2 * A₄ ^ 2 - 4 * A₄ ^ 3 - 4 * A₂ ^ 3 * A₆ - 27 * A₆ ^ 2 +
      18 * A₂ * A₄ * A₆ ≠ 0)
    {x₁ y₁ x₂ y₂ : ℚ}
    (hxy₁ : y₁ ^ 2 = x₁ ^ 3 + W.a₂ * x₁ ^ 2 + W.a₄ * x₁ + W.a₆)
    (hxy₂ : y₂ ^ 2 = x₂ ^ 3 + W.a₂ * x₂ ^ 2 + W.a₄ * x₂ + W.a₆)
    (hx12 : x₁ ≠ x₂)
    (q : ℕ)
    (hno_root : ∀ z : ZMod q,
      z ^ 3 + (A₂ : ZMod q) * z ^ 2 + (A₄ : ZMod q) * z + (A₆ : ZMod q) ≠ 0)
    {p₁ : ℕ} (hp₁ : p₁.Prime) (hp₁2 : p₁ ≠ 2) {n₁ : ℤ} {d₁ : ℕ}
    (hnd₁ : (d₁ : ℚ) * (u ^ 2 * x₁) = n₁) (hd₁ : ¬ p₁ ∣ d₁)
    (hmod₁ : modPNoHalving A₂ A₄ A₆ p₁ n₁ d₁)
    {p₂ : ℕ} (hp₂ : p₂.Prime) (hp₂2 : p₂ ≠ 2) {n₂ : ℤ} {d₂ : ℕ}
    (hnd₂ : (d₂ : ℚ) * (u ^ 2 * x₂) = n₂) (hd₂ : ¬ p₂ ∣ d₂)
    (hmod₂ : modPNoHalving A₂ A₄ A₆ p₂ n₂ d₂)
    {p₁₂ : ℕ} (hp₁₂ : p₁₂.Prime) (hp₁₂2 : p₁₂ ≠ 2) {n₁₂ : ℤ} {d₁₂ : ℕ}
    (hnd₁₂ : (d₁₂ : ℚ) * shortIntAddX A₂ (u ^ 2 * x₁) (u ^ 3 * y₁) (u ^ 2 * x₂) (u ^ 3 * y₂) =
      n₁₂)
    (hd₁₂ : ¬ p₁₂ ∣ d₁₂) (hmod₁₂ : modPNoHalving A₂ A₄ A₆ p₁₂ n₁₂ d₁₂) :
    W.IsElliptic ∧ W.toAffine.Nonsingular x₁ y₁ ∧ W.toAffine.Nonsingular x₂ y₂ ∧
      (∀ (hns₁ : W.toAffine.Nonsingular x₁ y₁) (hns₂ : W.toAffine.Nonsingular x₂ y₂),
        LinearIndependent ℤ ![Affine.Point.some x₁ y₁ hns₁, Affine.Point.some x₂ y₂ hns₂]) ∧
      2 ≤ Module.finrank ℤ W.toAffine.Point := by
  have : ((shortIntCurve A₂ A₄ A₆).baseChange ℚ).IsElliptic :=
    isElliptic_baseChange_shortIntCurve_of_discr_ne_zero hΔ
  obtain ⟨hnsW₁, hnsW₀₁⟩ :=
    nonsingular_pair_of_scale_shortIntCurve ha₁ ha₃ hu ha₂ ha₄ ha₆ hΔ hxy₁
  obtain ⟨hnsW₂, hnsW₀₂⟩ :=
    nonsingular_pair_of_scale_shortIntCurve ha₁ ha₃ hu ha₂ ha₄ ha₆ hΔ hxy₂
  have hX12 : u ^ 2 * x₁ ≠ u ^ 2 * x₂ := fun h ↦
    hx12 (mul_left_cancel₀ (pow_ne_zero 2 hu) h)
  obtain ⟨hnsW₀₁₂, hadd₁₂⟩ := add_shortIntCurve_some_of_ne hnsW₀₁ hnsW₀₂ hX12
  have h2tor := two_nsmul_eq_zero_imp_zero_of_zmod_no_root q hno_root
  have hQ₁ := not_mem_range_two_nsmul_of_zmod_obstruction_rat hp₁ hp₁2 hnsW₀₁ hnd₁ hd₁ hmod₁
  have hQ₂ := not_mem_range_two_nsmul_of_zmod_obstruction_rat hp₂ hp₂2 hnsW₀₂ hnd₂ hd₂ hmod₂
  have hQ₁₂ : Affine.Point.some (u ^ 2 * x₁) (u ^ 3 * y₁) hnsW₀₁ +
      Affine.Point.some (u ^ 2 * x₂) (u ^ 3 * y₂) hnsW₀₂ ∉ Set.range ((2 : ℕ) • ·) := by
    rw [hadd₁₂]
    exact not_mem_range_two_nsmul_of_zmod_obstruction_rat hp₁₂ hp₁₂2 hnsW₀₁₂ hnd₁₂ hd₁₂ hmod₁₂
  exact finish_rank_two_of_scale_shortInt ha₁ ha₃ hu ha₂ ha₄ ha₆ hΔ hnsW₁ hnsW₂ hnsW₀₁ hnsW₀₂
    (AddCommGroup.linearIndependent_int_pair_of_two_torsion_free h2tor hQ₁ hQ₂ hQ₁₂)

/-- Rank-$\ge 2$ scaling certificate (`ℤ/2ℤ` rational $2$-torsion case): when
`shortIntCurve A₂ A₄ A₆` has a unique integer $2$-torsion root $r_0$ (certified by an irreducible
quadratic cofactor modulo `q`) and all seven nonzero cosets $T_0, Q_1, Q_2, Q_1 + Q_2, Q_1 + T_0,
Q_2 + T_0, Q_1 + Q_2 + T_0$ are obstructed from halving modulo odd primes, $W$ is elliptic,
$(x_1, y_1)$ and $(x_2, y_2)$ are $\mathbb{Z}$-linearly independent on $W(\mathbb{Q})$, and
`2 ≤ Module.finrank ℤ W.toAffine.Point`. -/
theorem two_le_finrank_of_scale_shortInt_one_two_torsion {W : WeierstrassCurve ℚ}
    (ha₁ : W.a₁ = 0) (ha₃ : W.a₃ = 0) {u : ℚ} (hu : u ≠ 0) {A₂ A₄ A₆ r₀ : ℤ}
    (ha₂ : u ^ 2 * W.a₂ = A₂) (ha₄ : u ^ 4 * W.a₄ = A₄) (ha₆ : u ^ 6 * W.a₆ = A₆)
    (hΔ : A₂ ^ 2 * A₄ ^ 2 - 4 * A₄ ^ 3 - 4 * A₂ ^ 3 * A₆ - 27 * A₆ ^ 2 +
      18 * A₂ * A₄ * A₆ ≠ 0)
    (hr₀ : r₀ ^ 3 + A₂ * r₀ ^ 2 + A₄ * r₀ + A₆ = 0)
    (q : ℕ)
    (hcof : ∀ z : ZMod q,
      z ^ 2 + ((A₂ + r₀ : ℤ) : ZMod q) * z +
        ((r₀ ^ 2 + A₂ * r₀ + A₄ : ℤ) : ZMod q) ≠ 0)
    {x₁ y₁ x₂ y₂ : ℚ}
    (hxy₁ : y₁ ^ 2 = x₁ ^ 3 + W.a₂ * x₁ ^ 2 + W.a₄ * x₁ + W.a₆)
    (hxy₂ : y₂ ^ 2 = x₂ ^ 3 + W.a₂ * x₂ ^ 2 + W.a₄ * x₂ + W.a₆)
    (hx12 : x₁ ≠ x₂)
    (hXr₁ : u ^ 2 * x₁ ≠ r₀) (hXr₂ : u ^ 2 * x₂ ≠ r₀)
    (hXr₁₂ : shortIntAddX A₂ (u ^ 2 * x₁) (u ^ 3 * y₁) (u ^ 2 * x₂) (u ^ 3 * y₂) ≠ r₀)
    {pT : ℕ} (hpT : pT.Prime) (hpT2 : pT ≠ 2) (hmodT : modPNoHalving A₂ A₄ A₆ pT r₀ 1)
    {p₁ : ℕ} (hp₁ : p₁.Prime) (hp₁2 : p₁ ≠ 2) {n₁ : ℤ} {d₁ : ℕ}
    (hnd₁ : (d₁ : ℚ) * (u ^ 2 * x₁) = n₁) (hd₁ : ¬ p₁ ∣ d₁)
    (hmod₁ : modPNoHalving A₂ A₄ A₆ p₁ n₁ d₁)
    {p₂ : ℕ} (hp₂ : p₂.Prime) (hp₂2 : p₂ ≠ 2) {n₂ : ℤ} {d₂ : ℕ}
    (hnd₂ : (d₂ : ℚ) * (u ^ 2 * x₂) = n₂) (hd₂ : ¬ p₂ ∣ d₂)
    (hmod₂ : modPNoHalving A₂ A₄ A₆ p₂ n₂ d₂)
    {p₁₂ : ℕ} (hp₁₂ : p₁₂.Prime) (hp₁₂2 : p₁₂ ≠ 2) {n₁₂ : ℤ} {d₁₂ : ℕ}
    (hnd₁₂ : (d₁₂ : ℚ) * shortIntAddX A₂ (u ^ 2 * x₁) (u ^ 3 * y₁) (u ^ 2 * x₂) (u ^ 3 * y₂) =
      n₁₂)
    (hd₁₂ : ¬ p₁₂ ∣ d₁₂) (hmod₁₂ : modPNoHalving A₂ A₄ A₆ p₁₂ n₁₂ d₁₂)
    {p₁T : ℕ} (hp₁T : p₁T.Prime) (hp₁T2 : p₁T ≠ 2) {n₁T : ℤ} {d₁T : ℕ}
    (hnd₁T : (d₁T : ℚ) * shortIntAddX A₂ (u ^ 2 * x₁) (u ^ 3 * y₁) r₀ 0 = n₁T)
    (hd₁T : ¬ p₁T ∣ d₁T) (hmod₁T : modPNoHalving A₂ A₄ A₆ p₁T n₁T d₁T)
    {p₂T : ℕ} (hp₂T : p₂T.Prime) (hp₂T2 : p₂T ≠ 2) {n₂T : ℤ} {d₂T : ℕ}
    (hnd₂T : (d₂T : ℚ) * shortIntAddX A₂ (u ^ 2 * x₂) (u ^ 3 * y₂) r₀ 0 = n₂T)
    (hd₂T : ¬ p₂T ∣ d₂T) (hmod₂T : modPNoHalving A₂ A₄ A₆ p₂T n₂T d₂T)
    {p₁₂T : ℕ} (hp₁₂T : p₁₂T.Prime) (hp₁₂T2 : p₁₂T ≠ 2) {n₁₂T : ℤ} {d₁₂T : ℕ}
    (hnd₁₂T : (d₁₂T : ℚ) * shortIntAddX A₂
        (shortIntAddX A₂ (u ^ 2 * x₁) (u ^ 3 * y₁) (u ^ 2 * x₂) (u ^ 3 * y₂))
        (shortIntAddY A₂ (u ^ 2 * x₁) (u ^ 3 * y₁) (u ^ 2 * x₂) (u ^ 3 * y₂)) r₀ 0 = n₁₂T)
    (hd₁₂T : ¬ p₁₂T ∣ d₁₂T) (hmod₁₂T : modPNoHalving A₂ A₄ A₆ p₁₂T n₁₂T d₁₂T) :
    W.IsElliptic ∧ W.toAffine.Nonsingular x₁ y₁ ∧ W.toAffine.Nonsingular x₂ y₂ ∧
      (∀ (hns₁ : W.toAffine.Nonsingular x₁ y₁) (hns₂ : W.toAffine.Nonsingular x₂ y₂),
        LinearIndependent ℤ ![Affine.Point.some x₁ y₁ hns₁, Affine.Point.some x₂ y₂ hns₂]) ∧
      2 ≤ Module.finrank ℤ W.toAffine.Point := by
  have : ((shortIntCurve A₂ A₄ A₆).baseChange ℚ).IsElliptic :=
    isElliptic_baseChange_shortIntCurve_of_discr_ne_zero hΔ
  have heqT : ((shortIntCurve A₂ A₄ A₆).baseChange ℚ).toAffine.Equation (r₀ : ℚ) 0 := by
    rw [Affine.equation_iff]
    simp only [baseChange, map_a₁, map_a₂, map_a₃, map_a₄, map_a₆, shortIntCurve_a₁,
      shortIntCurve_a₂, shortIntCurve_a₃, shortIntCurve_a₄, shortIntCurve_a₆, map_zero, eq_intCast]
    have hq : ((r₀ ^ 3 + A₂ * r₀ ^ 2 + A₄ * r₀ + A₆ : ℤ) : ℚ) = 0 := by exact_mod_cast hr₀
    push_cast at hq
    linear_combination -hq
  have hnsT : ((shortIntCurve A₂ A₄ A₆).baseChange ℚ).toAffine.Nonsingular (r₀ : ℚ) 0 :=
    Affine.equation_iff_nonsingular.mp heqT
  obtain ⟨hnsW₁, hnsW₀₁⟩ :=
    nonsingular_pair_of_scale_shortIntCurve ha₁ ha₃ hu ha₂ ha₄ ha₆ hΔ hxy₁
  obtain ⟨hnsW₂, hnsW₀₂⟩ :=
    nonsingular_pair_of_scale_shortIntCurve ha₁ ha₃ hu ha₂ ha₄ ha₆ hΔ hxy₂
  have hX12 : u ^ 2 * x₁ ≠ u ^ 2 * x₂ := fun h ↦
    hx12 (mul_left_cancel₀ (pow_ne_zero 2 hu) h)
  obtain ⟨hnsW₀₁₂, hadd₁₂⟩ := add_shortIntCurve_some_of_ne hnsW₀₁ hnsW₀₂ hX12
  obtain ⟨hnsW₀₁T, hadd₁T⟩ := add_shortIntCurve_some_of_ne hnsW₀₁ hnsT hXr₁
  obtain ⟨hnsW₀₂T, hadd₂T⟩ := add_shortIntCurve_some_of_ne hnsW₀₂ hnsT hXr₂
  obtain ⟨hnsW₀₁₂T, hadd₁₂T⟩ := add_shortIntCurve_some_of_ne hnsW₀₁₂ hnsT hXr₁₂
  have h2tor := two_nsmul_eq_zero_imp_eq_zero_or_eq_of_zmod_cofactor_no_root hr₀ hnsT q hcof
  have hT_no : Affine.Point.some (r₀ : ℚ) 0 hnsT ∉ Set.range ((2 : ℕ) • ·) :=
    not_mem_range_two_nsmul_of_zmod_obstruction_rat hpT hpT2 hnsT (by simp)
      (Nat.Prime.not_dvd_one hpT) hmodT
  have hQ₁ := not_mem_range_two_nsmul_of_zmod_obstruction_rat hp₁ hp₁2 hnsW₀₁ hnd₁ hd₁ hmod₁
  have hQ₂ := not_mem_range_two_nsmul_of_zmod_obstruction_rat hp₂ hp₂2 hnsW₀₂ hnd₂ hd₂ hmod₂
  have hQ₁₂ : Affine.Point.some (u ^ 2 * x₁) (u ^ 3 * y₁) hnsW₀₁ +
      Affine.Point.some (u ^ 2 * x₂) (u ^ 3 * y₂) hnsW₀₂ ∉ Set.range ((2 : ℕ) • ·) := by
    rw [hadd₁₂]
    exact not_mem_range_two_nsmul_of_zmod_obstruction_rat hp₁₂ hp₁₂2 hnsW₀₁₂ hnd₁₂ hd₁₂ hmod₁₂
  have hQ₁T : Affine.Point.some (u ^ 2 * x₁) (u ^ 3 * y₁) hnsW₀₁ +
      Affine.Point.some (r₀ : ℚ) 0 hnsT ∉ Set.range ((2 : ℕ) • ·) := by
    rw [hadd₁T]
    exact not_mem_range_two_nsmul_of_zmod_obstruction_rat hp₁T hp₁T2 hnsW₀₁T hnd₁T hd₁T hmod₁T
  have hQ₂T : Affine.Point.some (u ^ 2 * x₂) (u ^ 3 * y₂) hnsW₀₂ +
      Affine.Point.some (r₀ : ℚ) 0 hnsT ∉ Set.range ((2 : ℕ) • ·) := by
    rw [hadd₂T]
    exact not_mem_range_two_nsmul_of_zmod_obstruction_rat hp₂T hp₂T2 hnsW₀₂T hnd₂T hd₂T hmod₂T
  have hQ₁₂T : Affine.Point.some (u ^ 2 * x₁) (u ^ 3 * y₁) hnsW₀₁ +
      Affine.Point.some (u ^ 2 * x₂) (u ^ 3 * y₂) hnsW₀₂ +
      Affine.Point.some (r₀ : ℚ) 0 hnsT ∉ Set.range ((2 : ℕ) • ·) := by
    rw [hadd₁₂, hadd₁₂T]
    exact not_mem_range_two_nsmul_of_zmod_obstruction_rat hp₁₂T hp₁₂T2 hnsW₀₁₂T hnd₁₂T hd₁₂T
      hmod₁₂T
  exact finish_rank_two_of_scale_shortInt ha₁ ha₃ hu ha₂ ha₄ ha₆ hΔ hnsW₁ hnsW₂ hnsW₀₁ hnsW₀₂
    (AddCommGroup.linearIndependent_int_pair_of_unique_two_torsion h2tor (fun _ ↦ hT_no)
      hQ₁ hQ₂ hQ₁₂ hQ₁T hQ₂T hQ₁₂T)

end RankTwo

end WeierstrassCurve

end Papers.arxiv_1702_08500

end
