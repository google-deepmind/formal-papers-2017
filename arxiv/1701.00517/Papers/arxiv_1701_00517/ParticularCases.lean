module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mitrofan M. Choban, Vasile Berinde, "A
   general concept of multiple fixed point for mappings defined on spaces with a distance",
   arXiv:1701.00517 (v1), https://arxiv.org/abs/1701.00517. Public domain dedication under CC0
   1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Topology.BMetricSpace.Contraction
public import PaperLib.Topology.MetricSpace.QuasiMetric.Basic
public import Papers.arxiv_1701_00517.SymmetricFixedPoints

/-!
# Specializations to Coupled, Triple, and $N$-Order Fixed Points (Section 5)

This module formalizes Section 5 of Choban and Berinde (`arXiv:1701.00517v1`), showing how
classical multidimensional fixed-point notions arise as specializations of `IsMultipleFixedPt`,
Theorems 4.3, 4.4, and 4.6, and Corollary 4.5, together with concrete non-vacuity instantiations
on genuine non-metric distance spaces:

1. **Coupled fixed points ($m = 2$, Bhaskar–Lakshmikantham / Sabetghadam–Masiha–Sanatpour)**:
   `coupledLam`, `IsCoupledFixedPt`, surjectivity of `coupledLam`, and existence/uniqueness of
   coupled fixed points via Theorems 4.3 and 4.6.
2. **Tripled fixed points ($m = 3$, Berinde–Borcut)**:
   `IsTripleFixedPt`, characterization via `berindeBorcutLam`, and existence/uniqueness for both
   $\lambda$-contractions and $\bar{\lambda}$-contractions via Theorems 4.3 and 4.6 and
   Corollary 4.5.
3. **Fixed points of $N$-order ($m = N$, Samet–Vetro)**:
   `sametVetroLam`, `IsSametVetroFixedPt`, surjectivity and exact fiber cardinality $N$, and
   existence/uniqueness via Theorems 4.3 and 4.6.
4. **Non-vacuity on genuine non-metric distance spaces**:
   concrete instantiations of Theorem 4.3 on a non-symmetric quasimetric space, Theorem 4.4 on a
   non-$F$-symmetric $N$-symmetric space, and Theorem 4.6 on the non-metric $2$-distance space
   $(\mathbb{R}, (x - y)^2)$.

## Main declarations

- `coupledLam`, `IsCoupledFixedPt`, `isMultipleFixedPt_coupledLam_iff`,
  `surjective_coupledLam`, `coupled_existsUnique_of_theorem_4_1`,
  `coupled_existsUnique_of_theorem_4_3`.
- `IsTripleFixedPt`, `isMultipleFixedPt_berindeBorcutLam_iff`,
  `triple_existsUnique_of_theorem_4_1`, `triple_existsUnique_of_theorem_4_1_bar`,
  `triple_existsUnique_of_second_coro_4_1_bar`, `triple_existsUnique_of_theorem_4_3`,
  `triple_existsUnique_of_theorem_4_3_bar`.
- `sametVetroLam`, `IsSametVetroFixedPt`, `isMultipleFixedPt_sametVetroLam_iff`,
  `surjective_sametVetroLam`, `card_filter_sametVetroLam_eq`,
  `sametVetro_existsUnique_of_theorem_4_1`, `sametVetro_existsUnique_of_theorem_4_3`.
- `nonvacuity_theorem_4_1_quasimetric`, `nonvacuity_theorem_4_2_nsymmetric`,
  `nonvacuity_theorem_4_3_bmetric`.

## Source correspondence

- `main.tex` (`arXiv:1701.00517v1`, Section 5):
  - Lines 546–547: `coupledLam`, `IsCoupledFixedPt`, `coupled_existsUnique_of_theorem_4_1`,
    `coupled_existsUnique_of_theorem_4_3`.
  - Lines 548–550 & 554: `IsTripleFixedPt`, `triple_existsUnique_of_theorem_4_1`,
    `triple_existsUnique_of_theorem_4_1_bar`, `triple_existsUnique_of_second_coro_4_1_bar`,
    `triple_existsUnique_of_theorem_4_3`, `triple_existsUnique_of_theorem_4_3_bar`.
  - Lines 551–552: `sametVetroLam`, `IsSametVetroFixedPt`, `surjective_sametVetroLam`,
    `card_filter_sametVetroLam_eq`, `sametVetro_existsUnique_of_theorem_4_1`,
    `sametVetro_existsUnique_of_theorem_4_3`.

## Implementation notes

Section 5's claim on line 554 regarding `berindeBorcutLam` and the preimage-union condition is
analyzed in `Papers.arxiv_1701_00517.MultipleContractions`; because `theorem_4_1_part2`,
`second_coro_4_1_part2`, and `theorem_4_3_part2` hold unconditionally for arbitrary $\lambda$,
the Berinde–Borcut $\bar{\lambda}$-contraction corollaries hold directly as well.
-/

public section

namespace Papers.arxiv_1701_00517

open Filter Set Finset
open scoped Topology

section CoupledFixedPoints

variable {X : Type*}

/-- The coupled fixed-point index family ($m = 2$): $\lambda_0 = (0, 1)$ and $\lambda_1 = (1, 0)$
(Section 5, line 546). -/
@[expose] def coupledLam : Fin 2 → Fin 2 → Fin 2
  | 0 => ![0, 1]
  | 1 => ![1, 0]

/-- A pair $(x, y) \in X \times X$ is a *coupled fixed point* of $F : X \times X \to X$ if
$F(x, y) = x$ and $F(y, x) = y$. -/
@[expose] def IsCoupledFixedPt (F : X → X → X) (x y : X) : Prop :=
  F x y = x ∧ F y x = y

/-- Definitional unfolding of `IsCoupledFixedPt`. -/
lemma isCoupledFixedPt_def (F : X → X → X) (x y : X) :
    IsCoupledFixedPt F x y = (F x y = x ∧ F y x = y) := rfl

/-- Characterization of `IsCoupledFixedPt`. -/
@[simp]
lemma isCoupledFixedPt_iff {F : X → X → X} {x y : X} :
    IsCoupledFixedPt F x y ↔ F x y = x ∧ F y x = y := Iff.rfl

/-- `coupledLam`-multiple fixed points coincide with coupled fixed points. -/
theorem isMultipleFixedPt_coupledLam_iff (F : X → X → X) (a : Fin 2 → X) :
    IsMultipleFixedPt (fun p : Fin 2 → X ↦ F (p 0) (p 1)) coupledLam a ↔
      IsCoupledFixedPt F (a 0) (a 1) := by
  rw [isMultipleFixedPt_iff_forall, Fin.forall_fin_two, isCoupledFixedPt_iff]
  simp only [coupledLam, Matrix.cons_val_zero, Matrix.cons_val_one, eq_comm]

/-- Each index map in `coupledLam` is surjective. -/
theorem surjective_coupledLam : ∀ i : Fin 2, Function.Surjective (coupledLam i) := by
  intro i y
  fin_cases i <;> fin_cases y
  · exact ⟨0, rfl⟩
  · exact ⟨1, rfl⟩
  · exact ⟨1, rfl⟩
  · exact ⟨0, rfl⟩

/-- Coupled fixed-point specialization of Theorem 4.3(1) in $(F, \lambda)$-bounded complete
$C$-distance spaces. -/
theorem coupled_existsUnique_of_theorem_4_1 [Nonempty X] {d : X → X → ℝ} (hd : IsCDistance d)
    (hc : Metric.IsSemimetricComplete d) {F : X → X → X}
    (hbdd : IsSpaceBounded d (fun p : Fin 2 → X ↦ F (p 0) (p 1)) coupledLam)
    (hF : IsLambdaContraction d (fun p : Fin 2 → X ↦ F (p 0) (p 1))) :
    ∃! p : X × X, IsCoupledFixedPt F p.1 p.2 := by
  obtain ⟨b, hb, huniq⟩ := (theorem_4_1_part1 hd hc coupledLam hbdd hF).2
  refine ⟨(b 0, b 1), (isMultipleFixedPt_coupledLam_iff F b).mp hb, ?_⟩
  rintro ⟨x, y⟩ hxy
  let c : Fin 2 → X := ![x, y]
  have hc_fix : IsMultipleFixedPt (fun p : Fin 2 → X ↦ F (p 0) (p 1)) coupledLam c :=
    (isMultipleFixedPt_coupledLam_iff F c).mpr hxy
  have hcb : c = b := huniq c hc_fix
  ext
  · exact congrFun hcb 0
  · exact congrFun hcb 1

/-- Coupled fixed-point specialization of Theorem 4.6(2) in complete symmetric $s$-distance
spaces. -/
theorem coupled_existsUnique_of_theorem_4_3 [Nonempty X] {s : ℝ} {d : X → X → ℝ}
    (hd : IsSSymmetric s d) (hc : Metric.IsSemimetricComplete d) {F : X → X → X}
    (hF : IsBarLambdaContraction d (fun p : Fin 2 → X ↦ F (p 0) (p 1))) :
    ∃! p : X × X, IsCoupledFixedPt F p.1 p.2 := by
  obtain ⟨b, hb, huniq⟩ := (theorem_4_3_part2 hd hc coupledLam hF).2
  refine ⟨(b 0, b 1), (isMultipleFixedPt_coupledLam_iff F b).mp hb, ?_⟩
  rintro ⟨x, y⟩ hxy
  let c : Fin 2 → X := ![x, y]
  have hc_fix : IsMultipleFixedPt (fun p : Fin 2 → X ↦ F (p 0) (p 1)) coupledLam c :=
    (isMultipleFixedPt_coupledLam_iff F c).mpr hxy
  have hcb : c = b := huniq c hc_fix
  ext
  · exact congrFun hcb 0
  · exact congrFun hcb 1

end CoupledFixedPoints

section TripleFixedPoints

variable {X : Type*}

/-- A triple $(x, y, z) \in X^3$ is a *tripled fixed point* of $F : X^3 \to X$ in the sense of
Berinde and Borcut if $F(x, y, z) = x$, $F(y, x, y) = y$, and $F(z, y, x) = z$. -/
@[expose] def IsTripleFixedPt (F : X → X → X → X) (x y z : X) : Prop :=
  F x y z = x ∧ F y x y = y ∧ F z y x = z

/-- Definitional unfolding of `IsTripleFixedPt`. -/
lemma isTripleFixedPt_def (F : X → X → X → X) (x y z : X) :
    IsTripleFixedPt F x y z = (F x y z = x ∧ F y x y = y ∧ F z y x = z) := rfl

/-- Characterization of `IsTripleFixedPt`. -/
@[simp]
lemma isTripleFixedPt_iff {F : X → X → X → X} {x y z : X} :
    IsTripleFixedPt F x y z ↔ F x y z = x ∧ F y x y = y ∧ F z y x = z := Iff.rfl

/-- `berindeBorcutLam`-multiple fixed points coincide with Berinde–Borcut tripled fixed points
(Section 5, line 548). -/
theorem isMultipleFixedPt_berindeBorcutLam_iff (F : X → X → X → X) (a : Fin 3 → X) :
    IsMultipleFixedPt (fun p : Fin 3 → X ↦ F (p 0) (p 1) (p 2)) berindeBorcutLam a ↔
      IsTripleFixedPt F (a 0) (a 1) (a 2) := by
  rw [isMultipleFixedPt_iff_forall, isTripleFixedPt_iff]
  refine ⟨fun h ↦ ⟨(h 0).symm, (h 1).symm, (h 2).symm⟩, fun ⟨h0, h1, h2⟩ i ↦ ?_⟩
  fin_cases i <;>
  · simp [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, h0, h1, h2]

private lemma existsUnique_isTripleFixedPt_of_berindeBorcutLam {F : X → X → X → X}
    (h : ∃! b : Fin 3 → X,
      IsMultipleFixedPt (fun p : Fin 3 → X ↦ F (p 0) (p 1) (p 2)) berindeBorcutLam b) :
    ∃! p : X × X × X, IsTripleFixedPt F p.1 p.2.1 p.2.2 := by
  obtain ⟨b, hb, huniq⟩ := h
  refine ⟨(b 0, b 1, b 2), (isMultipleFixedPt_berindeBorcutLam_iff F b).mp hb, ?_⟩
  rintro ⟨x, y, z⟩ hxyz
  let c : Fin 3 → X := ![x, y, z]
  have hc_fix : IsMultipleFixedPt (fun p : Fin 3 → X ↦ F (p 0) (p 1) (p 2)) berindeBorcutLam c :=
    (isMultipleFixedPt_berindeBorcutLam_iff F c).mpr hxyz
  have hcb : c = b := huniq c hc_fix
  refine Prod.ext (congrFun hcb 0) (Prod.ext (congrFun hcb 1) (congrFun hcb 2))

/-- Tripled fixed-point specialization of Theorem 4.3(1) in $(F, \lambda)$-bounded complete
$C$-distance spaces. -/
theorem triple_existsUnique_of_theorem_4_1 [Nonempty X] {d : X → X → ℝ} (hd : IsCDistance d)
    (hc : Metric.IsSemimetricComplete d) {F : X → X → X → X}
    (hbdd : IsSpaceBounded d (fun p : Fin 3 → X ↦ F (p 0) (p 1) (p 2)) berindeBorcutLam)
    (hF : IsLambdaContraction d (fun p : Fin 3 → X ↦ F (p 0) (p 1) (p 2))) :
    ∃! p : X × X × X, IsTripleFixedPt F p.1 p.2.1 p.2.2 :=
  existsUnique_isTripleFixedPt_of_berindeBorcutLam
    (theorem_4_1_part1 hd hc berindeBorcutLam hbdd hF).2

/-- Tripled fixed-point specialization of Theorem 4.3(2) for $\bar{\lambda}$-contractions in
$(F, \lambda)$-bounded complete $C$-distance spaces (holding unconditionally for Berinde–Borcut's
non-surjective family `berindeBorcutLam`). -/
theorem triple_existsUnique_of_theorem_4_1_bar [Nonempty X] {d : X → X → ℝ} (hd : IsCDistance d)
    (hc : Metric.IsSemimetricComplete d) {F : X → X → X → X}
    (hbdd : IsSpaceBounded d (fun p : Fin 3 → X ↦ F (p 0) (p 1) (p 2)) berindeBorcutLam)
    (hF : IsBarLambdaContraction d (fun p : Fin 3 → X ↦ F (p 0) (p 1) (p 2))) :
    ∃! p : X × X × X, IsTripleFixedPt F p.1 p.2.1 p.2.2 :=
  existsUnique_isTripleFixedPt_of_berindeBorcutLam
    (theorem_4_1_part2 hd hc berindeBorcutLam hbdd hF).2

/-- Tripled fixed-point specialization of Corollary 4.5(2) for $\bar{\lambda}$-contractions in
compact $N$-symmetric spaces (holding unconditionally for `berindeBorcutLam`). -/
theorem triple_existsUnique_of_second_coro_4_1_bar [Nonempty X] {d : X → X → ℝ}
    (hd : IsNSymmetric d) (hcomp : @CompactSpace X (Metric.semimetricTopology d))
    {F : X → X → X → X}
    (hF : IsBarLambdaContraction d (fun p : Fin 3 → X ↦ F (p 0) (p 1) (p 2))) :
    ∃! p : X × X × X, IsTripleFixedPt F p.1 p.2.1 p.2.2 :=
  existsUnique_isTripleFixedPt_of_berindeBorcutLam
    (second_coro_4_1_part2 hd hcomp berindeBorcutLam hF).2

/-- Tripled fixed-point specialization of Theorem 4.6(1) in complete symmetric $s$-distance
spaces. -/
theorem triple_existsUnique_of_theorem_4_3 [Nonempty X] {s : ℝ} {d : X → X → ℝ}
    (hd : IsSSymmetric s d) (hc : Metric.IsSemimetricComplete d) {F : X → X → X → X}
    (hF : IsLambdaContraction d (fun p : Fin 3 → X ↦ F (p 0) (p 1) (p 2))) :
    ∃! p : X × X × X, IsTripleFixedPt F p.1 p.2.1 p.2.2 :=
  existsUnique_isTripleFixedPt_of_berindeBorcutLam
    (theorem_4_3_part1 hd hc berindeBorcutLam hF).2

/-- Tripled fixed-point specialization of Theorem 4.6(2) for $\bar{\lambda}$-contractions in
complete symmetric $s$-distance spaces (holding unconditionally for `berindeBorcutLam`). -/
theorem triple_existsUnique_of_theorem_4_3_bar [Nonempty X] {s : ℝ} {d : X → X → ℝ}
    (hd : IsSSymmetric s d) (hc : Metric.IsSemimetricComplete d) {F : X → X → X → X}
    (hF : IsBarLambdaContraction d (fun p : Fin 3 → X ↦ F (p 0) (p 1) (p 2))) :
    ∃! p : X × X × X, IsTripleFixedPt F p.1 p.2.1 p.2.2 :=
  existsUnique_isTripleFixedPt_of_berindeBorcutLam
    (theorem_4_3_part2 hd hc berindeBorcutLam hF).2

end TripleFixedPoints

section SametVetroNOrder

variable {X : Type*}

/-- The Samet–Vetro cyclic index family of order $N$:
$\lambda_i(j) = i + j \pmod N$, so $\lambda_0 = \mathrm{id}$ and each $\lambda_i$ is the cyclic
shift starting at $i$ (Section 5, line 551). -/
@[expose] def sametVetroLam (N : ℕ) (i j : Fin N) : Fin N :=
  i + j

/-- A tuple $a \in X^N$ is a *fixed point of $N$-order* (Samet–Vetro) of $F : X^N \to X$ if
$a_i = F(a_i, a_{i+1}, \dots, a_{i+N-1})$ (indices modulo $N$) for all $i \in \mathrm{Fin}\,N$. -/
@[expose] def IsSametVetroFixedPt {N : ℕ} (F : (Fin N → X) → X) (a : Fin N → X) : Prop :=
  ∀ i : Fin N, a i = F (fun j ↦ a (i + j))

/-- Definitional unfolding of `IsSametVetroFixedPt`. -/
lemma isSametVetroFixedPt_def {N : ℕ} (F : (Fin N → X) → X) (a : Fin N → X) :
    IsSametVetroFixedPt F a = (∀ i : Fin N, a i = F (fun j ↦ a (i + j))) := rfl

/-- Characterization of `IsSametVetroFixedPt`. -/
@[simp]
lemma isSametVetroFixedPt_iff {N : ℕ} {F : (Fin N → X) → X} {a : Fin N → X} :
    IsSametVetroFixedPt F a ↔ ∀ i : Fin N, a i = F (fun j ↦ a (i + j)) := Iff.rfl

/-- `sametVetroLam N`-multiple fixed points coincide with Samet–Vetro fixed points of $N$-order. -/
theorem isMultipleFixedPt_sametVetroLam_iff {N : ℕ} (F : (Fin N → X) → X) (a : Fin N → X) :
    IsMultipleFixedPt F (sametVetroLam N) a ↔ IsSametVetroFixedPt F a := by
  rw [isMultipleFixedPt_iff_forall, isSametVetroFixedPt_iff]
  rfl

/-- Every cyclic shift `sametVetroLam N i` is surjective. -/
theorem surjective_sametVetroLam (N : ℕ) [NeZero N] (i : Fin N) :
    Function.Surjective (sametVetroLam N i) :=
  add_left_surjective i

/-- Every index $r \in \mathrm{Fin}\,N$ appears with exact multiplicity $N$ in `sametVetroLam N`. -/
theorem card_filter_sametVetroLam_eq (N : ℕ) [NeZero N] (r : Fin N) :
    (Finset.univ.filter fun p : Fin N × Fin N ↦ sametVetroLam N p.1 p.2 = r).card = N := by
  have hbij :
      (Finset.univ.filter fun p : Fin N × Fin N ↦ sametVetroLam N p.1 p.2 = r) =
        Finset.univ.image (fun i : Fin N ↦ (i, r - i)) := by
    ext ⟨i, j⟩
    rw [Finset.mem_filter]
    simp only [Finset.mem_univ, true_and, sametVetroLam, Finset.mem_image, Prod.mk.injEq]
    constructor
    · intro hij
      refine ⟨i, rfl, ?_⟩
      rw [← hij, add_sub_cancel_left]
    · rintro ⟨i', rfl, rfl⟩
      exact add_sub_cancel i' r
  rw [hbij, Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).1),
    Finset.card_univ, Fintype.card_fin]

/-- Samet–Vetro $N$-order fixed-point theorem via Theorem 4.3(2) in $(F, \lambda)$-bounded
complete $C$-distance spaces. -/
theorem sametVetro_existsUnique_of_theorem_4_1 [Nonempty X] {N : ℕ} {d : X → X → ℝ}
    (hd : IsCDistance d) (hc : Metric.IsSemimetricComplete d) {F : (Fin N → X) → X}
    (hbdd : IsSpaceBounded d F (sametVetroLam N)) (hF : IsBarLambdaContraction d F) :
    ∃! a : Fin N → X, IsSametVetroFixedPt F a := by
  obtain ⟨b, hb, huniq⟩ := (theorem_4_1_part2 hd hc (sametVetroLam N) hbdd hF).2
  exact ⟨b, (isMultipleFixedPt_sametVetroLam_iff F b).mp hb,
    fun c hc_sv ↦ huniq c ((isMultipleFixedPt_sametVetroLam_iff F c).mpr hc_sv)⟩

/-- Samet–Vetro $N$-order fixed-point theorem via Theorem 4.6(2) in complete symmetric
$s$-distance spaces. -/
theorem sametVetro_existsUnique_of_theorem_4_3 [Nonempty X] {N : ℕ} {s : ℝ}
    {d : X → X → ℝ} (hd : IsSSymmetric s d) (hc : Metric.IsSemimetricComplete d)
    {F : (Fin N → X) → X} (hF : IsBarLambdaContraction d F) :
    ∃! a : Fin N → X, IsSametVetroFixedPt F a := by
  obtain ⟨b, hb, huniq⟩ := (theorem_4_3_part2 hd hc (sametVetroLam N) hF).2
  exact ⟨b, (isMultipleFixedPt_sametVetroLam_iff F b).mp hb,
    fun c hc_sv ↦ huniq c ((isMultipleFixedPt_sametVetroLam_iff F c).mpr hc_sv)⟩

end SametVetroNOrder

section NonVacuityInstantiations

/-- Non-vacuity check for Theorem 4.3 on a genuine asymmetric quasimetric (non-metric) space:
on $X = [0, 1] \subset \mathbb{R}$ equipped with the asymmetric piecewise-linear quasimetric
$d(x, y) = 2(x - y)$ if $y \le x$ and $d(x, y) = y - x$ if $x < y$, $(X, d)$ is a non-symmetric
complete $C$-distance space, $(F, \lambda)$-bounded for $F(x_0, x_1) = (x_0 + x_1) / 8 + 1 / 4$,
and Theorem 4.3(1) yields the unique coupled fixed point $(1/3, 1/3)$. -/
theorem nonvacuity_theorem_4_1_quasimetric :
    ∃ (X : Type) (d : X → X → ℝ) (F : (Fin 2 → X) → X),
      Nonempty X ∧ ¬ IsSymmetric d ∧ IsCDistance d ∧ Metric.IsSemimetricComplete d ∧
      IsSpaceBounded d F coupledLam ∧ IsLambdaContraction d F ∧
      ∃! b : Fin 2 → X, IsMultipleFixedPt F coupledLam b := by
  classical
  let X := Set.Icc (0 : ℝ) 1
  let d : X → X → ℝ := fun x y ↦
    if (y : ℝ) ≤ (x : ℝ) then 2 * ((x : ℝ) - (y : ℝ)) else (y : ℝ) - (x : ℝ)
  have hd_bounds : ∀ x y : X, |(x : ℝ) - (y : ℝ)| ≤ d x y ∧ d x y ≤ 2 * |(x : ℝ) - (y : ℝ)| := by
    intro x y
    dsimp only [d]
    split_ifs with hyx
    · rw [abs_of_nonneg (sub_nonneg.mpr hyx)]
      constructor <;> linarith
    · push Not at hyx
      rw [abs_of_neg (sub_neg.mpr hyx)]
      constructor <;> linarith
  have hd_quasi : IsQuasimetric d := by
    refine ⟨⟨fun x y ↦ (abs_nonneg _).trans (hd_bounds x y).1,
      fun x y ↦ ⟨fun hsum ↦ ?_, fun hxy ↦ ?_⟩⟩, fun x y z ↦ ?_⟩
    · have h1 := (hd_bounds x y).1
      have h2 := (hd_bounds y x).1
      have habs : |(x : ℝ) - (y : ℝ)| = 0 := by
        linarith [abs_nonneg ((x : ℝ) - (y : ℝ)), abs_nonneg ((y : ℝ) - (x : ℝ))]
      exact Subtype.ext (sub_eq_zero.mp (abs_eq_zero.mp habs))
    · subst hxy
      simp [d]
    · dsimp only [d]
      split_ifs <;> linarith
  have hdC : IsCDistance d := by
    refine ⟨hd_quasi.isDistance, fun u x y _ hux huy ↦ ?_⟩
    rw [hd_quasi.isDistance.convergesTo_iff_eps] at hux huy
    by_contra hne
    have hxy_pos : 0 < |(x : ℝ) - (y : ℝ)| :=
      abs_pos.mpr (sub_ne_zero.mpr (Subtype.coe_ne_coe.mpr hne))
    obtain ⟨N₁, hN₁⟩ := hux (|(x : ℝ) - (y : ℝ)| / 2) (half_pos hxy_pos)
    obtain ⟨N₂, hN₂⟩ := huy (|(x : ℝ) - (y : ℝ)| / 2) (half_pos hxy_pos)
    let N := max N₁ N₂
    have h1 := (hd_bounds x (u N)).1.trans_lt (hN₁ N (le_max_left N₁ N₂))
    have h2 := (hd_bounds y (u N)).1.trans_lt (hN₂ N (le_max_right N₁ N₂))
    have htri : |(x : ℝ) - (y : ℝ)| ≤ |(x : ℝ) - (u N : ℝ)| + |(y : ℝ) - (u N : ℝ)| := by
      have hsub : (x : ℝ) - (y : ℝ) = ((x : ℝ) - (u N : ℝ)) - ((y : ℝ) - (u N : ℝ)) := by ring
      rw [hsub]
      exact abs_sub _ _
    linarith
  have hcomp : Metric.IsSemimetricComplete d := by
    rw [Metric.isSemimetricComplete_iff]
    intro u hu
    have hcauchy_real : CauchySeq (fun n ↦ (u n : ℝ)) := by
      rw [Metric.cauchySeq_iff]
      intro ε hε
      rw [Metric.isSemimetricCauchy_iff] at hu
      obtain ⟨N, hN⟩ := hu ε hε
      refine ⟨N, fun k hk l hl ↦ ?_⟩
      rw [Real.dist_eq]
      exact (hd_bounds (u k) (u l)).1.trans_lt (hN hk hl)
    obtain ⟨l, hl⟩ := cauchySeq_tendsto_of_complete hcauchy_real
    have hl_mem : l ∈ Set.Icc (0 : ℝ) 1 :=
      isClosed_Icc.mem_of_tendsto hl (Filter.Eventually.of_forall fun n ↦ (u n).2)
    refine ⟨⟨l, hl_mem⟩, hd_quasi.isDistance.convergesTo_iff_eps.mpr fun ε hε ↦ ?_⟩
    rw [Metric.tendsto_atTop] at hl
    obtain ⟨N, hN⟩ := hl (ε / 2) (half_pos hε)
    refine ⟨N, fun n hn ↦ ?_⟩
    have hdist : |l - (u n : ℝ)| < ε / 2 := by
      simpa only [Real.dist_eq, abs_sub_comm] using hN n hn
    calc d ⟨l, hl_mem⟩ (u n) ≤ 2 * |l - (u n : ℝ)| := (hd_bounds ⟨l, hl_mem⟩ (u n)).2
      _ < 2 * (ε / 2) := mul_lt_mul_of_pos_left hdist (by norm_num)
      _ = ε := mul_div_cancel₀ ε (by norm_num)
  let F : (Fin 2 → X) → X := fun p ↦
    ⟨((p 0 : ℝ) + (p 1 : ℝ)) / 8 + 1 / 4,
      ⟨by linarith [(p 0).2.1, (p 1).2.1], by linarith [(p 0).2.2, (p 1).2.2]⟩⟩
  have hbdd : IsSpaceBounded d F coupledLam := by
    intro a
    refine ⟨8, fun n ↦ ?_⟩
    have hle4 : ∀ u v : Fin 2 → X, prodMaxDist d u v ≤ 4 := fun u v ↦
      prodMaxDist_le_of_forall (by norm_num) fun i ↦ by
        have hb := (hd_bounds (u i) (v i)).2
        have habs : |(u i : ℝ) - (v i : ℝ)| ≤ 2 := by
          rw [abs_le]
          constructor <;> linarith [(u i).2.1, (u i).2.2, (v i).2.1, (v i).2.2]
        linarith
    linarith [hle4 a (picardSeq F coupledLam a n), hle4 (picardSeq F coupledLam a n) a]
  have hcontr : IsLambdaContraction d F := by
    refine isLambdaContraction_iff.mpr ⟨1 / 2, by norm_num, by norm_num, fun x y ↦ ?_⟩
    have h0 : |(x 0 : ℝ) - (y 0 : ℝ)| ≤ prodMaxDist d x y :=
      (hd_bounds (x 0) (y 0)).1.trans (le_prodMaxDist d x y 0)
    have h1 : |(x 1 : ℝ) - (y 1 : ℝ)| ≤ prodMaxDist d x y :=
      (hd_bounds (x 1) (y 1)).1.trans (le_prodMaxDist d x y 1)
    have habsF :
        |(F x : ℝ) - (F y : ℝ)| ≤ (|(x 0 : ℝ) - (y 0 : ℝ)| + |(x 1 : ℝ) - (y 1 : ℝ)|) / 8 := by
      have hsub :
          (F x : ℝ) - (F y : ℝ) = (((x 0 : ℝ) - (y 0 : ℝ)) + ((x 1 : ℝ) - (y 1 : ℝ))) / 8 := by
        dsimp only [F]
        ring
      rw [hsub, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 8)]
      exact div_le_div_of_nonneg_right (abs_add_le _ _) (by norm_num)
    calc d (F x) (F y) ≤ 2 * |(F x : ℝ) - (F y : ℝ)| := (hd_bounds (F x) (F y)).2
      _ ≤ 2 * ((|(x 0 : ℝ) - (y 0 : ℝ)| + |(x 1 : ℝ) - (y 1 : ℝ)|) / 8) :=
        mul_le_mul_of_nonneg_left habsF (by norm_num)
      _ ≤ (1 / 2) * prodMaxDist d x y := by linarith
  have hneX : Nonempty X := ⟨⟨0, Set.left_mem_Icc.mpr zero_le_one⟩⟩
  refine ⟨X, d, F, hneX, ?_, hdC, hcomp, hbdd, hcontr,
    (theorem_4_1_part1 hdC hcomp coupledLam hbdd hcontr).2⟩
  intro hsym
  have h01 := hsym.comm ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩ ⟨1, Set.right_mem_Icc.mpr zero_le_one⟩
  dsimp only [d] at h01
  norm_num at h01

/-- Non-vacuity check for Theorem 4.4 on a genuine non-$F$-symmetric $N$-symmetric space
(`Option ℕ` equipped with `nSymmNonCauchyDist`). -/
theorem nonvacuity_theorem_4_2_nsymmetric :
    ∃ (X : Type) (d : X → X → ℝ) (F : (Fin 2 → X) → X),
      Nonempty X ∧ IsNSymmetric d ∧ ¬ IsFDistance d ∧
      IsLambdaContractive d coupledLam F ∧
      ∃! b : Fin 2 → X, IsMultipleFixedPt F coupledLam b := by
  let shift : Option ℕ → Option ℕ
    | none => none
    | some n => some (n + 1)
  let F : (Fin 2 → Option ℕ) → Option ℕ := fun p ↦ shift (p 0)
  have hnotF : ¬ IsFDistance nSymmNonCauchyDist := by
    intro hF
    have hfsym : IsFSymmetric nSymmNonCauchyDist :=
      ⟨isNSymmetric_nSymmNonCauchyDist.isSymmetric, hF⟩
    have hconv_seq : DistanceConvergesTo nSymmNonCauchyDist Option.some none := by
      rw [distanceConvergesTo_iff, funext fun n ↦ nSymmNonCauchyDist_none_some n]
      exact tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    have hcauchy := hfsym.isSemimetricCauchy_of_distanceConvergesTo hconv_seq
    rw [Metric.isSemimetricCauchy_iff] at hcauchy
    obtain ⟨N, hN⟩ := hcauchy (1 / 2) (by norm_num)
    have hlt := hN le_rfl (by omega : N ≤ N + 2)
    rw [nSymmNonCauchyDist_some_some] at hlt
    rw [ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega)] at hlt
    have hpos : (0 : ℝ) < (1 / 2 : ℝ) ^ (min N (N + 2) + 2) := by positivity
    linarith
  have hshift_lt : ∀ u v : Option ℕ, 0 < nSymmNonCauchyDist u v →
      nSymmNonCauchyDist (shift u) (shift v) < nSymmNonCauchyDist u v := fun u v huv ↦ by
    cases u with
    | none =>
      cases v with
      | none =>
        rw [nSymmNonCauchyDist_none_none] at huv
        exact absurd huv (lt_irrefl 0)
      | some m =>
        dsimp only [shift]
        rw [nSymmNonCauchyDist_none_some, nSymmNonCauchyDist_none_some, pow_succ]
        linarith [pow_pos (by norm_num : (0 : ℝ) < 1 / 2) m]
    | some n =>
      cases v with
      | none =>
        dsimp only [shift]
        rw [nSymmNonCauchyDist_some_none, nSymmNonCauchyDist_some_none, pow_succ]
        linarith [pow_pos (by norm_num : (0 : ℝ) < 1 / 2) n]
      | some m =>
        by_cases hnm : n = m
        · subst hnm
          rw [nSymmNonCauchyDist_some_some] at huv
          simp at huv
        · have hnm1 : n + 1 ≠ m + 1 := by omega
          have hmin : min (n + 1) (m + 1) = min n m + 1 := Nat.succ_min_succ n m
          dsimp only [shift]
          rw [nSymmNonCauchyDist_some_some, nSymmNonCauchyDist_some_some,
            ite_eq_right_iff.mpr (fun h0 ↦ absurd h0 hnm1),
            ite_eq_right_iff.mpr (fun h0 ↦ absurd h0 hnm)]
          split_ifs with hadj1 hadj2 hadj2
          · rw [hmin, pow_succ]
            linarith [pow_pos (by norm_num : (0 : ℝ) < 1 / 2) (min n m)]
          · exfalso; omega
          · exfalso; omega
          · rw [hmin]
            have hpow : (1 / 2 : ℝ) ^ (min n m + 1 + 2) < (1 / 2 : ℝ) ^ (min n m + 2) := by
              rw [pow_succ]; linarith [pow_pos (by norm_num : (0 : ℝ) < 1 / 2) (min n m + 2)]
            linarith
  have hcontr : IsLambdaContractive nSymmNonCauchyDist coupledLam F := by
    rw [isLambdaContractive_iff, isContractive_iff]
    intro x y hpos
    refine (prodMaxDist_lt_iff).mpr fun i ↦ ?_
    fin_cases i
    · dsimp only [lambdaMap_apply, F, coupledLam, Matrix.cons_val_zero]
      by_cases hx0y0 : x 0 = y 0
      · rw [hx0y0, show nSymmNonCauchyDist (shift (y 0)) (shift (y 0)) = 0 by
          cases shift (y 0) <;> simp]
        exact hpos
      · have h0pos : 0 < nSymmNonCauchyDist (x 0) (y 0) :=
          isNSymmetric_nSymmNonCauchyDist.isSymmetric.pos_of_ne hx0y0
        exact (hshift_lt (x 0) (y 0) h0pos).trans_le (le_prodMaxDist nSymmNonCauchyDist x y 0)
    · dsimp only [lambdaMap_apply, F, coupledLam, Matrix.cons_val_one, Matrix.cons_val_zero]
      by_cases hx1y1 : x 1 = y 1
      · rw [hx1y1, show nSymmNonCauchyDist (shift (y 1)) (shift (y 1)) = 0 by
          cases shift (y 1) <;> simp]
        exact hpos
      · have h1pos : 0 < nSymmNonCauchyDist (x 1) (y 1) :=
          isNSymmetric_nSymmNonCauchyDist.isSymmetric.pos_of_ne hx1y1
        exact (hshift_lt (x 1) (y 1) h1pos).trans_le (le_prodMaxDist nSymmNonCauchyDist x y 1)
  have horb_shift : ∀ (n : ℕ) (w : Option ℕ), shift^[n + 1] w =
      match w with | none => none | some k => some (k + n + 1) := by
    intro n w
    induction n with
    | zero => cases w <;> simp [shift]
    | succ n ih =>
      rw [Function.iterate_succ_apply', ih]
      cases w <;> simp [shift, Nat.add_assoc]
  have horb_eq : ∀ (a : Fin 2 → Option ℕ) (n : ℕ) (i : Fin 2),
      picardSeq F coupledLam a (n + 1) i = shift^[n + 1] (a i) := by
    intro a n i
    induction n with
    | zero =>
      fin_cases i
      · rw [Nat.zero_add, picardSeq_succ, picardSeq_zero, lambdaMap_apply]
        dsimp only [F, coupledLam, Matrix.cons_val_zero]
        rfl
      · rw [Nat.zero_add, picardSeq_succ, picardSeq_zero, lambdaMap_apply]
        dsimp only [F, coupledLam, Matrix.cons_val_one, Matrix.cons_val_zero]
        rfl
    | succ n ih =>
      rw [picardSeq_succ, lambdaMap_apply]
      have hidx0 : coupledLam i 0 = i := by fin_cases i <;> rfl
      dsimp only [F]
      rw [hidx0, ih, ← Function.iterate_succ_apply' shift]
  have hconv_none : ∀ a : Fin 2 → Option ℕ,
      DistanceConvergesTo (prodMaxDist nSymmNonCauchyDist) (picardSeq F coupledLam a)
        (fun _ ↦ none) := by
    intro a
    rw [distanceConvergesTo_prodMaxDist_iff isNSymmetric_nSymmNonCauchyDist.isSymmetric.isDistance]
    intro i
    rw [isNSymmetric_nSymmNonCauchyDist.isSymmetric.isDistance.convergesTo_iff_eps]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (1 / 2 : ℝ) < 1)
    refine ⟨N + 1, fun n hn ↦ ?_⟩
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
    have hidx : N + 1 + m = (N + m) + 1 := by omega
    rw [hidx, horb_eq a (N + m) i, horb_shift (N + m) (a i)]
    cases ha : a i with
    | none =>
      rw [nSymmNonCauchyDist_none_none]
      exact hε
    | some k =>
      rw [nSymmNonCauchyDist_none_some]
      have hpow : (1 / 2 : ℝ) ^ (k + (N + m) + 1) ≤ (1 / 2 : ℝ) ^ N :=
        pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
          (by norm_num : (1 / 2 : ℝ) ≤ 1) (by omega)
      exact hpow.trans_lt hN
  have hdN_prod := isNDistance_prodMaxDist isNSymmetric_nSymmNonCauchyDist.isNDistance 2
  have hacc : ∀ a : Fin 2 → Option ℕ,
      ∃ b : Fin 2 → Option ℕ,
        @ClusterPt (Fin 2 → Option ℕ) (Metric.semimetricTopology (prodMaxDist nSymmNonCauchyDist)) b
          (Filter.map (picardSeq F coupledLam a) atTop) := fun a ↦
    ⟨fun _ ↦ none, hdN_prod.clusterPt_iff_exists_subseq.mpr
      ⟨id, strictMono_id, hconv_none a⟩⟩
  have hreg : ∀ a : Fin 2 → Option ℕ,
      Tendsto (fun n ↦ prodMaxDist nSymmNonCauchyDist (picardSeq F coupledLam a n)
        (picardSeq F coupledLam a (n + 1))) atTop (nhds 0) := by
    intro a
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (1 / 2 : ℝ) < 1)
    refine ⟨N + 1, fun n hn ↦ ?_⟩
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
    have hidx1 : N + 1 + m = (N + m) + 1 := by omega
    rw [hidx1]
    rw [Real.dist_eq, sub_zero, abs_of_nonneg
      (prodMaxDist_nonneg isNSymmetric_nSymmNonCauchyDist.isSymmetric.isDistance _ _)]
    refine prodMaxDist_lt_of_forall hε fun i ↦ ?_
    rw [horb_eq a (N + m) i, horb_eq a (N + m + 1) i,
      horb_shift (N + m) (a i), horb_shift (N + m + 1) (a i)]
    cases ha : a i with
    | none =>
      rw [nSymmNonCauchyDist_none_none]
      exact hε
    | some k =>
      rw [nSymmNonCauchyDist_some_some]
      have hne : k + (N + m) + 1 ≠ k + (N + m + 1) + 1 := by omega
      have hadj : (k + (N + m) + 1) + 1 = k + (N + m + 1) + 1 := by omega
      rw [ite_eq_right_iff.mpr (fun h0 ↦ absurd h0 hne),
        ite_eq_left_iff.mpr (fun h0 ↦ absurd (Or.inl hadj) h0)]
      have hmin : min (k + (N + m) + 1) (k + (N + m + 1) + 1) = k + (N + m) + 1 := by omega
      rw [hmin]
      have hpow : (1 / 2 : ℝ) ^ (k + (N + m) + 1) ≤ (1 / 2 : ℝ) ^ N :=
        pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
          (by norm_num : (1 / 2 : ℝ) ≤ 1) (by omega)
      exact hpow.trans_lt hN
  exact ⟨Option ℕ, nSymmNonCauchyDist, F, inferInstance, isNSymmetric_nSymmNonCauchyDist, hnotF,
    hcontr, (theorem_4_2_part1 isNSymmetric_nSymmNonCauchyDist coupledLam hcontr hacc hreg).2⟩

/-- Non-vacuity check for Theorem 4.6 on a genuine non-metric symmetric $2$-distance space
(`BMetric.sqDist` on `ℝ`, where $d(x, y) = (x - y)^2$ violates the triangle inequality). -/
theorem nonvacuity_theorem_4_3_bmetric :
    ∃ (F : (Fin 2 → ℝ) → ℝ),
      IsSSymmetric 2 BMetric.sqDist ∧ ¬ IsQuasimetric BMetric.sqDist ∧
      Metric.IsSemimetricComplete BMetric.sqDist ∧
      IsLambdaContraction BMetric.sqDist F ∧
      ∃! b : Fin 2 → ℝ, IsMultipleFixedPt F coupledLam b := by
  have hssym : IsSSymmetric 2 BMetric.sqDist := by
    have hb := BMetric.isBMetric_two_sqDist
    refine ⟨isSymmetric_iff_isSemimetric.mpr (Metric.isSemimetric_iff.mpr
      ⟨hb.nonneg, fun _ _ ↦ hb.eq_zero_iff, hb.symm⟩),
      by norm_num, (isSymmetric_iff_isSemimetric.mpr (Metric.isSemimetric_iff.mpr
        ⟨hb.nonneg, fun _ _ ↦ hb.eq_zero_iff, hb.symm⟩)).isDistance, hb.triangle⟩
  have hnot_quasi : ¬ IsQuasimetric BMetric.sqDist := by
    intro hq
    have htri := hq.triangle 0 1 2
    simp [BMetric.sqDist_apply] at htri
    norm_num at htri
  have hcomp : Metric.IsSemimetricComplete BMetric.sqDist :=
    (hssym.isSymmetric.bMetricIsComplete_iff).mp BMetric.isComplete_sqDist
  let F : (Fin 2 → ℝ) → ℝ := fun p ↦ (p 0 + p 1) / 4
  have hcontr : IsLambdaContraction BMetric.sqDist F := by
    refine isLambdaContraction_iff.mpr ⟨1 / 4, by norm_num, by norm_num, fun x y ↦ ?_⟩
    simp only [F, BMetric.sqDist_apply]
    have h0 : (x 0 - y 0) ^ 2 ≤ prodMaxDist BMetric.sqDist x y :=
      le_prodMaxDist BMetric.sqDist x y 0
    have h1 : (x 1 - y 1) ^ 2 ≤ prodMaxDist BMetric.sqDist x y :=
      le_prodMaxDist BMetric.sqDist x y 1
    have hsq : ((x 0 + x 1) / 4 - (y 0 + y 1) / 4) ^ 2 ≤
        ((x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2) / 8 := by
      have hdiff : ((x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2) / 8 -
          ((x 0 + x 1) / 4 - (y 0 + y 1) / 4) ^ 2 =
          ((x 0 - y 0 - (x 1 - y 1)) ^ 2) / 16 := by ring
      have hnonneg : 0 ≤ ((x 0 - y 0 - (x 1 - y 1)) ^ 2) / 16 := by positivity
      linarith
    linarith
  exact ⟨F, hssym, hnot_quasi, hcomp, hcontr, (theorem_4_3_part1 hssym hcomp coupledLam hcontr).2⟩

end NonVacuityInstantiations

end Papers.arxiv_1701_00517
