module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ammar Husain, "Completeness of the Six
   Vertex Model with Reflecting Boundary Conditions", arXiv:1709.07416 (v1),
   https://arxiv.org/abs/1709.07416v1. Original paper copyright (c) 2017 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Kronecker

/-!
# Six-Vertex R-Matrix, Diagonal Reflection Matrix, and Fundamental Equations

Formalizes the Boltzmann weight parametrization $b(x) = \sinh x$, the trigonometric six-vertex
$R$-matrix $R(x)$, the diagonal boundary reflection matrix $K(x, \xi)$, the quantum Yang-Baxter
equation, and Sklyanin's boundary reflection equation from Section 2.1 of `arXiv:1709.07416v1`.

## Main declarations

- `Papers.arxiv_1709_07416.b`: Boltzmann weight function $b(x) = \sinh x$ on $\mathbb{C}$.
- `Papers.arxiv_1709_07416.rMatrix`: Six-vertex $R$-matrix on $\mathbb{C}^2 \otimes \mathbb{C}^2$.
- `Papers.arxiv_1709_07416.yang_baxter`: The quantum Yang-Baxter equation
  $R_{12}(u) R_{13}(u+v) R_{23}(v) = R_{23}(v) R_{13}(u+v) R_{12}(u)$.
- `Papers.arxiv_1709_07416.kMatrix`: Diagonal reflection matrix $K(x, \xi)$ on $\mathbb{C}^2$.
- `Papers.arxiv_1709_07416.reflection_equation`: Sklyanin's boundary reflection equation
  $R_{12}(u-v) K_1(u) R_{21}(u+v) K_2(v) = K_2(v) R_{12}(u+v) K_1(u) R_{21}(u-v)$.

## Source correspondence

- `ReflectingBC12.tex` Section 2.1 (unnumbered displays for the six-vertex $R$-matrix and
  diagonal reflection matrix $K$, lines 161–185; both satisfy the Yang-Baxter and reflection
  equations identically for all complex parameters).
-/

public section

namespace Papers.arxiv_1709_07416

open Matrix
open scoped Kronecker

/-! ### Boltzmann Weight Function and Hyperbolic Identities -/

/-- Boltzmann weight parametrization $b(x) = \sinh x$ for the trigonometric six-vertex model. -/
@[expose] noncomputable def b (x : ℂ) : ℂ := Complex.sinh x

/-- Definitional unfolding of the Boltzmann weight function `b`. -/
theorem b_def (x : ℂ) : b x = Complex.sinh x := rfl

@[simp]
theorem b_zero : b 0 = 0 := Complex.sinh_zero

@[simp]
theorem b_neg (x : ℂ) : b (-x) = -b x := Complex.sinh_neg x

/-- Exponential formula $b(x) = (e^x - e^{-x}) / 2$. -/
theorem b_eq_exp_sub (x : ℂ) : b x = (Complex.exp x - Complex.exp (-x)) / 2 := rfl

/-- Addition formula for $b(x) = \sinh x$. -/
theorem b_add (x y : ℂ) : b (x + y) = b x * Complex.cosh y + Complex.cosh x * b y :=
  Complex.sinh_add x y

/-- Subtraction formula for $b(x) = \sinh x$. -/
theorem b_sub (x y : ℂ) : b (x - y) = b x * Complex.cosh y - Complex.cosh x * b y :=
  Complex.sinh_sub x y

/-- Product identity $b(x + y) b(x - y) = b(x)^2 - b(y)^2$. -/
theorem b_add_mul_b_sub (x y : ℂ) : b (x + y) * b (x - y) = b x ^ 2 - b y ^ 2 := by
  simp only [b_eq_exp_sub, sub_eq_add_neg, Complex.exp_add, neg_add, neg_neg]
  have hx : Complex.exp x ≠ 0 := Complex.exp_ne_zero x
  have hy : Complex.exp y ≠ 0 := Complex.exp_ne_zero y
  rw [Complex.exp_neg x, Complex.exp_neg y]
  field_simp
  ring

/-- Yang-Baxter scalar identity $b(u + \eta) b(v + \eta) = b(u) b(v) + b(\eta) b(u + v + \eta)$. -/
theorem b_yb_scalar (η u v : ℂ) :
    b (u + η) * b (v + η) = b u * b v + b η * b (u + v + η) := by
  simp only [b_eq_exp_sub, sub_eq_add_neg, Complex.exp_add, neg_add]
  have hη : Complex.exp η ≠ 0 := Complex.exp_ne_zero η
  have hu : Complex.exp u ≠ 0 := Complex.exp_ne_zero u
  have hv : Complex.exp v ≠ 0 := Complex.exp_ne_zero v
  rw [Complex.exp_neg η, Complex.exp_neg u, Complex.exp_neg v]
  field_simp
  ring

/-- Reflection scalar identity for diagonal $K$-matrices. -/
theorem b_refl_scalar (ξ u v : ℂ) :
    b (u + v) * b (u + ξ) * b (v - ξ) + b (u - v) * b (u + ξ) * b (v + ξ) =
      b (u - v) * b (u - ξ) * b (v - ξ) + b (u + v) * b (u - ξ) * b (v + ξ) := by
  simp only [b_eq_exp_sub, sub_eq_add_neg, Complex.exp_add, neg_add, neg_neg]
  have hξ : Complex.exp ξ ≠ 0 := Complex.exp_ne_zero ξ
  have hu : Complex.exp u ≠ 0 := Complex.exp_ne_zero u
  have hv : Complex.exp v ≠ 0 := Complex.exp_ne_zero v
  rw [Complex.exp_neg ξ, Complex.exp_neg u, Complex.exp_neg v]
  field_simp
  ring

/-! ### Trigonometric Six-Vertex R-Matrix -/

/-- Six-vertex $R$-matrix $R(x)$ with crossing parameter $\eta$ on
$\mathbb{C}^2 \otimes \mathbb{C}^2$, indexed by `(Fin 2 × Fin 2)` where `0` denotes spin up
($e_+$) and `1` denotes spin down ($e_-$). -/
@[expose] noncomputable def rMatrix (η x : ℂ) : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  Matrix.of fun p q ↦
    if p = q then
      if p.1 = p.2 then b (x + η) else b x
    else if p = q.swap then
      b η
    else
      0

/-- Definitional matrix formula for `rMatrix`. -/
theorem rMatrix_def (η x : ℂ) :
    rMatrix η x = Matrix.of fun p q ↦
      if p = q then (if p.1 = p.2 then b (x + η) else b x)
      else if p = q.swap then b η
      else 0 := rfl

@[simp]
theorem rMatrix_apply_00_00 (η x : ℂ) : rMatrix η x (0, 0) (0, 0) = b (x + η) := by
  simp [rMatrix_def]

@[simp]
theorem rMatrix_apply_01_01 (η x : ℂ) : rMatrix η x (0, 1) (0, 1) = b x := by
  simp [rMatrix_def]

@[simp]
theorem rMatrix_apply_01_10 (η x : ℂ) : rMatrix η x (0, 1) (1, 0) = b η := by
  simp [rMatrix_def]

@[simp]
theorem rMatrix_apply_10_01 (η x : ℂ) : rMatrix η x (1, 0) (0, 1) = b η := by
  simp [rMatrix_def]

@[simp]
theorem rMatrix_apply_10_10 (η x : ℂ) : rMatrix η x (1, 0) (1, 0) = b x := by
  simp [rMatrix_def]

@[simp]
theorem rMatrix_apply_11_11 (η x : ℂ) : rMatrix η x (1, 1) (1, 1) = b (x + η) := by
  simp [rMatrix_def]

/-- Entry evaluation of `rMatrix` off the six-vertex ice-rule positions. -/
theorem rMatrix_apply_of_ne (η x : ℂ) {p q : Fin 2 × Fin 2} (h1 : p ≠ q) (h2 : p ≠ q.swap) :
    rMatrix η x p q = 0 := by
  simp [rMatrix_def, h1, h2]

/-- Permutation symmetry $R_{21}(x) = R_{12}(x)$ of the six-vertex $R$-matrix. -/
theorem rMatrix_swap (η x : ℂ) (p q : Fin 2 × Fin 2) :
    rMatrix η x p.swap q.swap = rMatrix η x p q := by
  fin_cases p <;> fin_cases q <;> simp [rMatrix_def]

/-- Unitarity relation $R(x) R(-x) = (b(\eta)^2 - b(x)^2) I_4$. -/
theorem rMatrix_unitarity (η x : ℂ) :
    rMatrix η x * rMatrix η (-x) =
      (b η ^ 2 - b x ^ 2) • (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) := by
  have hdiag : b (x + η) * b (-x + η) = b η ^ 2 - b x ^ 2 := by
    rw [add_comm x η, neg_add_eq_sub, b_add_mul_b_sub]
  ext p q
  fin_cases p <;> fin_cases q <;>
    simp [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two, rMatrix_def, hdiag] <;>
    ring

/-! ### Three-Space Embeddings and the Quantum Yang-Baxter Equation -/

/-- Embedding $R_{12}(u)$ acting on tensor factors $1$ and $2$ of
$\mathbb{C}^2 \otimes \mathbb{C}^2 \otimes \mathbb{C}^2$. -/
@[expose] noncomputable def rMatrix12 (η u : ℂ) :
    Matrix (Fin 2 × Fin 2 × Fin 2) (Fin 2 × Fin 2 × Fin 2) ℂ :=
  Matrix.of fun a c ↦
    if a.2.2 = c.2.2 then rMatrix η u (a.1, a.2.1) (c.1, c.2.1) else 0

/-- Embedding $R_{13}(u)$ acting on tensor factors $1$ and $3$ of
$\mathbb{C}^2 \otimes \mathbb{C}^2 \otimes \mathbb{C}^2$. -/
@[expose] noncomputable def rMatrix13 (η u : ℂ) :
    Matrix (Fin 2 × Fin 2 × Fin 2) (Fin 2 × Fin 2 × Fin 2) ℂ :=
  Matrix.of fun a c ↦
    if a.2.1 = c.2.1 then rMatrix η u (a.1, a.2.2) (c.1, c.2.2) else 0

/-- Embedding $R_{23}(u)$ acting on tensor factors $2$ and $3$ of
$\mathbb{C}^2 \otimes \mathbb{C}^2 \otimes \mathbb{C}^2$. -/
@[expose] noncomputable def rMatrix23 (η u : ℂ) :
    Matrix (Fin 2 × Fin 2 × Fin 2) (Fin 2 × Fin 2 × Fin 2) ℂ :=
  Matrix.of fun a c ↦
    if a.1 = c.1 then rMatrix η u (a.2.1, a.2.2) (c.2.1, c.2.2) else 0

@[simp]
theorem rMatrix12_apply (η u : ℂ) (a c : Fin 2 × Fin 2 × Fin 2) :
    rMatrix12 η u a c = if a.2.2 = c.2.2 then rMatrix η u (a.1, a.2.1) (c.1, c.2.1) else 0 := rfl

@[simp]
theorem rMatrix13_apply (η u : ℂ) (a c : Fin 2 × Fin 2 × Fin 2) :
    rMatrix13 η u a c = if a.2.1 = c.2.1 then rMatrix η u (a.1, a.2.2) (c.1, c.2.2) else 0 := rfl

@[simp]
theorem rMatrix23_apply (η u : ℂ) (a c : Fin 2 × Fin 2 × Fin 2) :
    rMatrix23 η u a c = if a.1 = c.1 then rMatrix η u (a.2.1, a.2.2) (c.2.1, c.2.2) else 0 := rfl

private lemma with_exp_ne_zero (η u v : ℂ) {P : Prop}
    (h : Complex.exp η ≠ 0 → Complex.exp u ≠ 0 → Complex.exp v ≠ 0 → P) : P :=
  h (Complex.exp_ne_zero η) (Complex.exp_ne_zero u) (Complex.exp_ne_zero v)

private theorem yang_baxter_00 (η u v : ℂ) (a3 c1 c2 c3 : Fin 2) :
    (rMatrix12 η u * rMatrix13 η (u + v) * rMatrix23 η v) (0, 0, a3) (c1, c2, c3) =
      (rMatrix23 η v * rMatrix13 η (u + v) * rMatrix12 η u) (0, 0, a3) (c1, c2, c3) :=
  with_exp_ne_zero η u v fun hη hu hv ↦ by
    fin_cases a3 <;> fin_cases c1 <;> fin_cases c2 <;> fin_cases c3 <;>
      simp [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two, rMatrix_def,
        b_eq_exp_sub, Complex.exp_add, Complex.exp_neg] <;> field_simp <;> ring

private theorem yang_baxter_01 (η u v : ℂ) (a3 c1 c2 c3 : Fin 2) :
    (rMatrix12 η u * rMatrix13 η (u + v) * rMatrix23 η v) (0, 1, a3) (c1, c2, c3) =
      (rMatrix23 η v * rMatrix13 η (u + v) * rMatrix12 η u) (0, 1, a3) (c1, c2, c3) :=
  with_exp_ne_zero η u v fun hη hu hv ↦ by
    fin_cases a3 <;> fin_cases c1 <;> fin_cases c2 <;> fin_cases c3 <;>
      simp [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two, rMatrix_def,
        b_eq_exp_sub, Complex.exp_add, Complex.exp_neg] <;> field_simp <;> ring

private theorem yang_baxter_10 (η u v : ℂ) (a3 c1 c2 c3 : Fin 2) :
    (rMatrix12 η u * rMatrix13 η (u + v) * rMatrix23 η v) (1, 0, a3) (c1, c2, c3) =
      (rMatrix23 η v * rMatrix13 η (u + v) * rMatrix12 η u) (1, 0, a3) (c1, c2, c3) :=
  with_exp_ne_zero η u v fun hη hu hv ↦ by
    fin_cases a3 <;> fin_cases c1 <;> fin_cases c2 <;> fin_cases c3 <;>
      simp [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two, rMatrix_def,
        b_eq_exp_sub, Complex.exp_add, Complex.exp_neg] <;> field_simp <;> ring

private theorem yang_baxter_11 (η u v : ℂ) (a3 c1 c2 c3 : Fin 2) :
    (rMatrix12 η u * rMatrix13 η (u + v) * rMatrix23 η v) (1, 1, a3) (c1, c2, c3) =
      (rMatrix23 η v * rMatrix13 η (u + v) * rMatrix12 η u) (1, 1, a3) (c1, c2, c3) :=
  with_exp_ne_zero η u v fun hη hu hv ↦ by
    fin_cases a3 <;> fin_cases c1 <;> fin_cases c2 <;> fin_cases c3 <;>
      simp [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two, rMatrix_def,
        b_eq_exp_sub, Complex.exp_add, Complex.exp_neg] <;> field_simp <;> ring

/-- The quantum Yang-Baxter equation
$R_{12}(u) R_{13}(u+v) R_{23}(v) = R_{23}(v) R_{13}(u+v) R_{12}(u)$ on
$\mathbb{C}^2 \otimes \mathbb{C}^2 \otimes \mathbb{C}^2$. -/
theorem yang_baxter (η u v : ℂ) :
    rMatrix12 η u * rMatrix13 η (u + v) * rMatrix23 η v =
      rMatrix23 η v * rMatrix13 η (u + v) * rMatrix12 η u := by
  ext ⟨a1, a2, a3⟩ ⟨c1, c2, c3⟩
  fin_cases a1 <;> fin_cases a2
  · exact yang_baxter_00 η u v a3 c1 c2 c3
  · exact yang_baxter_01 η u v a3 c1 c2 c3
  · exact yang_baxter_10 η u v a3 c1 c2 c3
  · exact yang_baxter_11 η u v a3 c1 c2 c3

/-! ### Diagonal Reflection Matrix and Sklyanin's Reflection Equation -/

/-- Diagonal reflection matrix $K(x, \xi) = \mathrm{diag}(b(x + \xi), -b(x - \xi))$
on $\mathbb{C}^2$. -/
@[expose] noncomputable def kMatrix (ξ x : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.diagonal ![b (x + ξ), -b (x - ξ)]

/-- Definitional formula for `kMatrix`. -/
theorem kMatrix_def (ξ x : ℂ) : kMatrix ξ x = Matrix.diagonal ![b (x + ξ), -b (x - ξ)] := rfl

@[simp]
theorem kMatrix_apply_zero_zero (ξ x : ℂ) : kMatrix ξ x 0 0 = b (x + ξ) := by
  simp [kMatrix_def]

@[simp]
theorem kMatrix_apply_one_one (ξ x : ℂ) : kMatrix ξ x 1 1 = -b (x - ξ) := by
  simp [kMatrix_def]

@[simp]
theorem kMatrix_apply_zero_one (ξ x : ℂ) : kMatrix ξ x 0 1 = 0 := by
  simp [kMatrix_def]

@[simp]
theorem kMatrix_apply_one_zero (ξ x : ℂ) : kMatrix ξ x 1 0 = 0 := by
  simp [kMatrix_def]

/-- First-space embedding $K_1(u) = K(u, \xi) \otimes I_2$ on
$\mathbb{C}^2 \otimes \mathbb{C}^2$. -/
@[expose] noncomputable def kMatrix1 (ξ u : ℂ) : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  kMatrix ξ u ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)

/-- Second-space embedding $K_2(v) = I_2 \otimes K(v, \xi)$ on
$\mathbb{C}^2 \otimes \mathbb{C}^2$. -/
@[expose] noncomputable def kMatrix2 (ξ v : ℂ) : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  (1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ kMatrix ξ v

@[simp]
theorem kMatrix1_apply (ξ u : ℂ) (p q : Fin 2 × Fin 2) :
    kMatrix1 ξ u p q = kMatrix ξ u p.1 q.1 * (1 : Matrix (Fin 2) (Fin 2) ℂ) p.2 q.2 := rfl

@[simp]
theorem kMatrix2_apply (ξ v : ℂ) (p q : Fin 2 × Fin 2) :
    kMatrix2 ξ v p q = (1 : Matrix (Fin 2) (Fin 2) ℂ) p.1 q.1 * kMatrix ξ v p.2 q.2 := rfl

private theorem reflection_equation_zero (η ξ u v : ℂ) (a2 c1 c2 : Fin 2) :
    (rMatrix η (u - v) * kMatrix1 ξ u * rMatrix η (u + v) * kMatrix2 ξ v) (0, a2) (c1, c2) =
      (kMatrix2 ξ v * rMatrix η (u + v) * kMatrix1 ξ u * rMatrix η (u - v)) (0, a2) (c1, c2) := by
  have hξ : Complex.exp ξ ≠ 0 := Complex.exp_ne_zero ξ
  have hu : Complex.exp u ≠ 0 := Complex.exp_ne_zero u
  have hv : Complex.exp v ≠ 0 := Complex.exp_ne_zero v
  fin_cases a2 <;> fin_cases c1 <;> fin_cases c2 <;>
    simp [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two, rMatrix_def,
      b_eq_exp_sub, sub_eq_add_neg, Complex.exp_add, neg_neg, Complex.exp_neg] <;>
    field_simp <;>
    ring

private theorem reflection_equation_one (η ξ u v : ℂ) (a2 c1 c2 : Fin 2) :
    (rMatrix η (u - v) * kMatrix1 ξ u * rMatrix η (u + v) * kMatrix2 ξ v) (1, a2) (c1, c2) =
      (kMatrix2 ξ v * rMatrix η (u + v) * kMatrix1 ξ u * rMatrix η (u - v)) (1, a2) (c1, c2) := by
  have hξ : Complex.exp ξ ≠ 0 := Complex.exp_ne_zero ξ
  have hu : Complex.exp u ≠ 0 := Complex.exp_ne_zero u
  have hv : Complex.exp v ≠ 0 := Complex.exp_ne_zero v
  fin_cases a2 <;> fin_cases c1 <;> fin_cases c2 <;>
    simp [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two, rMatrix_def,
      b_eq_exp_sub, sub_eq_add_neg, Complex.exp_add, neg_neg, Complex.exp_neg] <;>
    field_simp; ring

/-- Sklyanin's boundary reflection equation
$R_{12}(u-v) K_1(u) R_{21}(u+v) K_2(v) = K_2(v) R_{12}(u+v) K_1(u) R_{21}(u-v)$
(using $R_{21} = R_{12}$ by `rMatrix_swap`). -/
theorem reflection_equation (η ξ u v : ℂ) :
    rMatrix η (u - v) * kMatrix1 ξ u * rMatrix η (u + v) * kMatrix2 ξ v =
      kMatrix2 ξ v * rMatrix η (u + v) * kMatrix1 ξ u * rMatrix η (u - v) := by
  ext ⟨a1, a2⟩ ⟨c1, c2⟩
  fin_cases a1
  · exact reflection_equation_zero η ξ u v a2 c1 c2
  · exact reflection_equation_one η ξ u v a2 c1 c2

end Papers.arxiv_1709_07416
