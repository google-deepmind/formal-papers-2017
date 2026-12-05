module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tianshui Ma, Abdenacer Makhlouf, Sergei
   Silvestrov, "Curved O-operator systems", arXiv:1710.05232v2,
   https://arxiv.org/abs/1710.05232v2. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1710_05232.CurvedOOperator
import Mathlib.Tactic.Ring

/-!
# Two-Dimensional Curved and Uncurved $\mathcal{O}$-Operator Families

Formalization of Example 3.4 of Tianshui Ma, Abdenacer Makhlouf, and Sergei Silvestrov, *Curved
$\mathcal{O}$-operator systems* (`arXiv:1710.05232v2`, *Comm. Algebra* 52(12) (2024), 5186–5202):
the two-dimensional commutative unital associative $K$-algebra `TwoDimAlg K` with basis
$\{e_1, e_2\}$ ($e_1^2 = e_1$, $e_1 e_2 = e_2 e_1 = e_2^2 = e_2$), three explicit bimodules
(`ex23Bimodule₁`, `ex23Bimodule₂`, `ex23Bimodule₃`), all fifteen curved families and eight uncurved
families with strict non-uncurvedness proofs, nontrivial morphisms, and the morphism-intertwining
separation witness `ex23_id_hom_not_strict`.

## Main declarations

- `TwoDimAlg`, `TwoDimAlg.e₁`, `TwoDimAlg.e₂`, `TwoDimAlg.toProdAlgEquiv`: the 2-dimensional
  commutative associative $K$-algebra of Example 3.4 and its isomorphism with $K \times K$.
- `scaleAlgMap`, `ex23Bimodule₁`, `ex23_1_curved_families`, `ex23_1_curved_families_not_uncurved`,
  `ex23_1_uncurved_families`: first 1-dimensional bimodule and its 7 curved and 8 uncurved families.
- `ex23Bimodule₂`, `ex23_2_curved_families`, `ex23_2_curved_families_not_uncurved`: second
  1-dimensional bimodule and its 7 curved families.
- `ex23Bimodule₃`, `ex23R₃`, `ex23S₃`, `ex23Curv₃`, `isCurvedOOperator_ex23_3`,
  `not_isOOperatorPair_ex23_3`, `ex23InlCurvedOOperatorHom`, `ex23_id_hom_not_strict`:
  2-dimensional bimodule family, nontrivial morphism, and strict-morphism separation witness.

## Source correspondence

- `CurvedOoperatorSystemsSubmCARev3.tex` (Section 3.1):
  - Example 3.4: `TwoDimAlg`, `ex23Bimodule₁`, `ex23_1_curved_families`,
    `ex23_1_uncurved_families`, `ex23Bimodule₂`, `ex23_2_curved_families`, `ex23Bimodule₃`,
    `isCurvedOOperator_ex23_3`, `not_isOOperatorPair_ex23_3`.
  - Definition 3.1 separation witness: `ex23_id_hom_not_strict`.
-/

@[expose] public section

namespace Papers.arxiv_1710_05232

section TwoDimAlgebra

/-- The two-dimensional commutative associative $K$-algebra with basis $\{e_1, e_2\}$ and
multiplication $e_1 e_1 = e_1$, $e_1 e_2 = e_2$, $e_2 e_1 = e_2$, $e_2 e_2 = e_2$, where an
element $(c_1, c_2)$ represents $c_1 e_1 + c_2 e_2$. -/
@[ext]
structure TwoDimAlg (K : Type*) where
  /-- Coefficient of the first basis vector $e_1$ (the multiplicative unit). -/
  c₁ : K
  /-- Coefficient of the second basis vector $e_2$. -/
  c₂ : K

namespace TwoDimAlg
section Operations
variable {K : Type*} [CommRing K]

instance instZero : Zero (TwoDimAlg K) := ⟨⟨0, 0⟩⟩
instance instInhabited : Inhabited (TwoDimAlg K) := ⟨0⟩
instance instOne : One (TwoDimAlg K) := ⟨⟨1, 0⟩⟩
instance instAdd : Add (TwoDimAlg K) := ⟨fun x y ↦ ⟨x.c₁ + y.c₁, x.c₂ + y.c₂⟩⟩
instance instNeg : Neg (TwoDimAlg K) := ⟨fun x ↦ ⟨-x.c₁, -x.c₂⟩⟩
instance instSub : Sub (TwoDimAlg K) := ⟨fun x y ↦ ⟨x.c₁ - y.c₁, x.c₂ - y.c₂⟩⟩
instance instSMulNat : SMul ℕ (TwoDimAlg K) := ⟨fun n x ↦ ⟨n • x.c₁, n • x.c₂⟩⟩
instance instSMulInt : SMul ℤ (TwoDimAlg K) := ⟨fun z x ↦ ⟨z • x.c₁, z • x.c₂⟩⟩
instance instSMul : SMul K (TwoDimAlg K) := ⟨fun k x ↦ ⟨k * x.c₁, k * x.c₂⟩⟩
instance instNatCast : NatCast (TwoDimAlg K) := ⟨fun n ↦ ⟨n, 0⟩⟩
instance instIntCast : IntCast (TwoDimAlg K) := ⟨fun z ↦ ⟨z, 0⟩⟩
instance instMul : Mul (TwoDimAlg K) :=
  ⟨fun x y ↦ ⟨x.c₁ * y.c₁, x.c₁ * y.c₂ + x.c₂ * y.c₁ + x.c₂ * y.c₂⟩⟩

@[simp, grind =] lemma zero_c₁ : (0 : TwoDimAlg K).c₁ = 0 := rfl
@[simp, grind =] lemma zero_c₂ : (0 : TwoDimAlg K).c₂ = 0 := rfl
@[simp, grind =] lemma one_c₁ : (1 : TwoDimAlg K).c₁ = 1 := rfl
@[simp, grind =] lemma one_c₂ : (1 : TwoDimAlg K).c₂ = 0 := rfl
@[simp, grind =] lemma add_c₁ (x y : TwoDimAlg K) : (x + y).c₁ = x.c₁ + y.c₁ := rfl
@[simp, grind =] lemma add_c₂ (x y : TwoDimAlg K) : (x + y).c₂ = x.c₂ + y.c₂ := rfl
@[simp, grind =] lemma neg_c₁ (x : TwoDimAlg K) : (-x).c₁ = -x.c₁ := rfl
@[simp, grind =] lemma neg_c₂ (x : TwoDimAlg K) : (-x).c₂ = -x.c₂ := rfl
@[simp, grind =] lemma sub_c₁ (x y : TwoDimAlg K) : (x - y).c₁ = x.c₁ - y.c₁ := rfl
@[simp, grind =] lemma sub_c₂ (x y : TwoDimAlg K) : (x - y).c₂ = x.c₂ - y.c₂ := rfl
@[simp] lemma nsmul_c₁ (n : ℕ) (x : TwoDimAlg K) : (n • x).c₁ = n • x.c₁ := rfl
@[simp] lemma nsmul_c₂ (n : ℕ) (x : TwoDimAlg K) : (n • x).c₂ = n • x.c₂ := rfl
@[simp] lemma zsmul_c₁ (z : ℤ) (x : TwoDimAlg K) : (z • x).c₁ = z • x.c₁ := rfl
@[simp] lemma zsmul_c₂ (z : ℤ) (x : TwoDimAlg K) : (z • x).c₂ = z • x.c₂ := rfl
@[simp] lemma natCast_c₁ (n : ℕ) : (n : TwoDimAlg K).c₁ = n := rfl
@[simp] lemma natCast_c₂ (n : ℕ) : (n : TwoDimAlg K).c₂ = 0 := rfl
@[simp] lemma intCast_c₁ (z : ℤ) : (z : TwoDimAlg K).c₁ = z := rfl
@[simp] lemma intCast_c₂ (z : ℤ) : (z : TwoDimAlg K).c₂ = 0 := rfl
@[simp, grind =] lemma smul_c₁ (k : K) (x : TwoDimAlg K) : (k • x).c₁ = k * x.c₁ := rfl
@[simp, grind =] lemma smul_c₂ (k : K) (x : TwoDimAlg K) : (k • x).c₂ = k * x.c₂ := rfl
@[simp, grind =] lemma mul_c₁ (x y : TwoDimAlg K) : (x * y).c₁ = x.c₁ * y.c₁ := rfl
@[simp, grind =] lemma mul_c₂ (x y : TwoDimAlg K) :
    (x * y).c₂ = x.c₁ * y.c₂ + x.c₂ * y.c₁ + x.c₂ * y.c₂ := rfl

instance instCommRing : CommRing (TwoDimAlg K) where
  add_assoc _ _ _ := by ext <;> simp <;> ring
  zero_add _ := by ext <;> simp
  add_zero _ := by ext <;> simp
  nsmul n x := n • x
  nsmul_zero _ := by ext <;> simp
  nsmul_succ n x := by ext <;> simp [add_smul]
  zsmul z x := z • x
  zsmul_zero' _ := by ext <;> simp
  zsmul_succ' n x := by ext <;> simp [add_smul]
  zsmul_neg' n x := by ext <;> simp <;> ring
  neg_add_cancel _ := by ext <;> simp
  add_comm _ _ := by ext <;> simp [add_comm]
  sub_eq_add_neg _ _ := by ext <;> simp [sub_eq_add_neg]
  mul_assoc _ _ _ := by ext <;> simp <;> ring
  one_mul _ := by ext <;> simp
  mul_one _ := by ext <;> simp
  left_distrib _ _ _ := by ext <;> simp <;> ring
  right_distrib _ _ _ := by ext <;> simp <;> ring
  zero_mul _ := by ext <;> simp
  mul_zero _ := by ext <;> simp
  mul_comm _ _ := by ext <;> simp <;> ring
  natCast_zero := by ext <;> simp
  natCast_succ n := by ext <;> simp
  intCast_ofNat n := by ext <;> simp
  intCast_negSucc n := by ext <;> simp

instance instModule : Module K (TwoDimAlg K) where
  one_smul _ := by ext <;> simp
  mul_smul _ _ _ := by ext <;> simp [mul_assoc]
  smul_zero _ := by ext <;> simp
  smul_add _ _ _ := by ext <;> simp [mul_add]
  add_smul _ _ _ := by ext <;> simp [add_mul]
  zero_smul _ := by ext <;> simp

instance instAlgebra : Algebra K (TwoDimAlg K) :=
  Algebra.ofModule (fun _ _ _ ↦ by ext <;> simp <;> ring)
    (fun _ _ _ ↦ by ext <;> simp <;> ring)

variable (K) in
/-- First standard basis element $e_1$ of `TwoDimAlg K`. -/
def e₁ : TwoDimAlg K := ⟨1, 0⟩
variable (K) in
/-- Second standard basis element $e_2$ of `TwoDimAlg K`. -/
def e₂ : TwoDimAlg K := ⟨0, 1⟩

@[simp, grind =] lemma e₁_c₁ : (e₁ K).c₁ = 1 := rfl
@[simp, grind =] lemma e₁_c₂ : (e₁ K).c₂ = 0 := rfl
@[simp, grind =] lemma e₂_c₁ : (e₂ K).c₁ = 0 := rfl
@[simp, grind =] lemma e₂_c₂ : (e₂ K).c₂ = 1 := rfl
@[simp, grind =] lemma e₁_mul_e₁ : e₁ K * e₁ K = e₁ K := by ext <;> simp
@[simp, grind =] lemma e₁_mul_e₂ : e₁ K * e₂ K = e₂ K := by ext <;> simp
@[simp, grind =] lemma e₂_mul_e₁ : e₂ K * e₁ K = e₂ K := by ext <;> simp
@[simp, grind =] lemma e₂_mul_e₂ : e₂ K * e₂ K = e₂ K := by ext <;> simp
@[simp, grind =]
lemma e₁_sub_e₂_mul_self : (e₁ K - e₂ K) * (e₁ K - e₂ K) = e₁ K - e₂ K := by ext <;> simp
@[simp, grind =] lemma e₁_sub_e₂_mul_e₂ : (e₁ K - e₂ K) * e₂ K = 0 := by ext <;> simp
@[simp, grind =] lemma e₂_mul_e₁_sub_e₂ : e₂ K * (e₁ K - e₂ K) = 0 := by ext <;> simp

/-- Basis expansion $x = x.c_1 \cdot e_1 + x.c_2 \cdot e_2$ in `TwoDimAlg K`. -/
theorem eq_smul_e₁_add_smul_e₂ (x : TwoDimAlg K) : x = x.c₁ • e₁ K + x.c₂ • e₂ K := by
  ext <;> simp

variable (K) in
/-- Canonical $K$-algebra isomorphism `TwoDimAlg K ≃ₐ[K] K × K` given by
$(c_1, c_2) \mapsto (c_1, c_1 + c_2)$. -/
def toProdAlgEquiv : TwoDimAlg K ≃ₐ[K] K × K where
  toFun x := (x.c₁, x.c₁ + x.c₂)
  invFun p := ⟨p.1, p.2 - p.1⟩
  left_inv x := by ext <;> simp
  right_inv p := by ext <;> simp
  map_mul' x y := by ext <;> simp; ring
  map_add' x y := by ext <;> simp [add_left_comm, add_comm]
  commutes' k := by ext <;> simp [Algebra.algebraMap_eq_smul_one]

@[simp, grind =] lemma toProdAlgEquiv_apply (x : TwoDimAlg K) :
    toProdAlgEquiv K x = (x.c₁, x.c₁ + x.c₂) := rfl

end Operations
end TwoDimAlg
end TwoDimAlgebra

section ExplicitTwoDimFamilies

variable {K : Type*} [CommRing K]

/-- The $K$-linear map $x \mapsto x \cdot a$ from $K$ into `TwoDimAlg K`. -/
def scaleAlgMap (a : TwoDimAlg K) : K →ₗ[K] TwoDimAlg K where
  toFun x := x • a
  map_add' x y := add_smul x y a
  map_smul' c x := mul_smul c x a

lemma scaleAlgMap_def (a : TwoDimAlg K) :
    scaleAlgMap a =
      ⟨⟨fun x ↦ x • a, fun x y ↦ add_smul x y a⟩, fun c x ↦ mul_smul c x a⟩ := rfl
@[simp, grind =] lemma scaleAlgMap_apply (a : TwoDimAlg K) (x : K) :
    scaleAlgMap a x = x • a := rfl
@[simp] private lemma scaleAlgMap_zero : scaleAlgMap (0 : TwoDimAlg K) = 0 := by ext <;> simp

private lemma twoDimAlg_smul_mul_smul_eq (a : TwoDimAlg K) {w x y : K} (ha : a * a = w • a) :
    (x • a) * (y • a) = (w * (x * y)) • a := by
  rw [smul_mul_assoc, mul_smul_comm, smul_smul, ha, smul_smul, mul_comm w]

variable (K) in
/-- First 1-dimensional bimodule over `TwoDimAlg K` on $K$, determined by $e_1 \triangleright 1 = 1$
and $e_2 \triangleright 1 = 1 \triangleleft e_1 = 1 \triangleleft e_2 = 0$. -/
def ex23Bimodule₁ : AssocBimodule K (TwoDimAlg K) K where
  lsmul := LinearMap.mk₂ K (fun a v ↦ a.c₁ * v)
    (fun _ _ _ ↦ by simp [add_mul]) (fun _ _ _ ↦ by simp [mul_assoc])
    (fun _ _ _ ↦ by simp [mul_add]) (fun _ _ _ ↦ by simp; ring)
  rsmul := 0
  lsmul_mul' _ _ _ := by simp [mul_assoc]
  rsmul_lsmul' _ _ _ := by simp
  rsmul_mul' _ _ _ := by simp

@[simp, grind =] lemma ex23Bimodule₁_lsmul (a : TwoDimAlg K) (v : K) :
    (ex23Bimodule₁ K).lsmul a v = a.c₁ * v := rfl
@[simp, grind =] lemma ex23Bimodule₁_rsmul (v : K) (a : TwoDimAlg K) :
    (ex23Bimodule₁ K).rsmul v a = 0 := by simp [ex23Bimodule₁]

/-- Exact criterion for `(scaleAlgMap r, scaleAlgMap s, w • mul)` to form a curved
$\mathcal{O}$-operator system on `ex23Bimodule₁ K`. -/
theorem isCurvedOOperator_ex23Bimodule₁_iff (r s : TwoDimAlg K) (w : K) :
    IsCurvedOOperator (ex23Bimodule₁ K) (scaleAlgMap r) (scaleAlgMap s)
        (w • LinearMap.mul K K) ↔
      r * r = (r.c₁ + w) • r ∧ s * s = (r.c₁ + w) • s := by
  constructor
  · rintro ⟨hL, hR⟩
    have h1 := hL 1 1; have h2 := hR 1 1
    simp only [scaleAlgMap_apply, one_smul, ex23Bimodule₁_lsmul, ex23Bimodule₁_rsmul,
      add_zero, LinearMap.smul_apply, LinearMap.mul_apply', mul_one, smul_eq_mul] at h1 h2
    exact ⟨h1, h2⟩
  · rintro ⟨hr, hs⟩
    refine ⟨fun x y ↦ ?_, fun x y ↦ ?_⟩ <;>
      simp only [scaleAlgMap_apply, ex23Bimodule₁_lsmul, TwoDimAlg.smul_c₁,
        ex23Bimodule₁_rsmul, add_zero, LinearMap.smul_apply, LinearMap.mul_apply', smul_eq_mul]
    · rw [twoDimAlg_smul_mul_smul_eq r hr]; congr 1; ring
    · rw [twoDimAlg_smul_mul_smul_eq s hs]; congr 1; ring

private lemma scaleAlgMap_not_isOOperatorPair_of_fst (r s : TwoDimAlg K)
    (h : r * r ≠ r.c₁ • r) :
    ¬ IsOOperatorPair (ex23Bimodule₁ K) (scaleAlgMap r) (scaleAlgMap s) := by
  intro ⟨hL, _⟩; apply h
  simpa only [scaleAlgMap_apply, one_smul, ex23Bimodule₁_lsmul, ex23Bimodule₁_rsmul,
    add_zero, mul_one] using hL 1 1

private lemma scaleAlgMap_not_isOOperatorPair_of_snd (r s : TwoDimAlg K)
    (h : s * s ≠ r.c₁ • s) :
    ¬ IsOOperatorPair (ex23Bimodule₁ K) (scaleAlgMap r) (scaleAlgMap s) := by
  intro ⟨_, hR⟩; apply h
  simpa only [scaleAlgMap_apply, one_smul, ex23Bimodule₁_lsmul, ex23Bimodule₁_rsmul,
    add_zero, mul_one] using hR 1 1

/-- All seven explicit curved $\mathcal{O}$-operator families on `ex23Bimodule₁`. -/
theorem ex23_1_curved_families (p : K) :
    IsCurvedOOperator (ex23Bimodule₁ K) 0 (scaleAlgMap (p • TwoDimAlg.e₁ K))
      (p • LinearMap.mul K K) ∧
    IsCurvedOOperator (ex23Bimodule₁ K) 0 (scaleAlgMap (p • TwoDimAlg.e₂ K))
      (p • LinearMap.mul K K) ∧
    IsCurvedOOperator (ex23Bimodule₁ K) 0
      (scaleAlgMap (p • (TwoDimAlg.e₁ K - TwoDimAlg.e₂ K))) (p • LinearMap.mul K K) ∧
    IsCurvedOOperator (ex23Bimodule₁ K) (scaleAlgMap (p • TwoDimAlg.e₂ K)) 0
      (p • LinearMap.mul K K) ∧
    IsCurvedOOperator (ex23Bimodule₁ K) (scaleAlgMap (p • TwoDimAlg.e₂ K))
      (scaleAlgMap (p • TwoDimAlg.e₂ K)) (p • LinearMap.mul K K) ∧
    IsCurvedOOperator (ex23Bimodule₁ K) (scaleAlgMap (p • TwoDimAlg.e₂ K))
      (scaleAlgMap (p • TwoDimAlg.e₁ K)) (p • LinearMap.mul K K) ∧
    IsCurvedOOperator (ex23Bimodule₁ K) (scaleAlgMap (p • TwoDimAlg.e₂ K))
      (scaleAlgMap (p • (TwoDimAlg.e₁ K - TwoDimAlg.e₂ K))) (p • LinearMap.mul K K) := by
  rw [← scaleAlgMap_zero]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    exact (isCurvedOOperator_ex23Bimodule₁_iff _ _ p).mpr ⟨by simp, by simp⟩

/-- None of the seven curved families on `ex23Bimodule₁` is an uncurved $\mathcal{O}$-operator
system whenever $p^2 \ne 0$. -/
theorem ex23_1_curved_families_not_uncurved {p : K} (hp : p * p ≠ 0) :
    ¬ IsOOperatorPair (ex23Bimodule₁ K) 0 (scaleAlgMap (p • TwoDimAlg.e₁ K)) ∧
    ¬ IsOOperatorPair (ex23Bimodule₁ K) 0 (scaleAlgMap (p • TwoDimAlg.e₂ K)) ∧
    ¬ IsOOperatorPair (ex23Bimodule₁ K) 0
      (scaleAlgMap (p • (TwoDimAlg.e₁ K - TwoDimAlg.e₂ K))) ∧
    ¬ IsOOperatorPair (ex23Bimodule₁ K) (scaleAlgMap (p • TwoDimAlg.e₂ K)) 0 ∧
    ¬ IsOOperatorPair (ex23Bimodule₁ K) (scaleAlgMap (p • TwoDimAlg.e₂ K))
      (scaleAlgMap (p • TwoDimAlg.e₂ K)) ∧
    ¬ IsOOperatorPair (ex23Bimodule₁ K) (scaleAlgMap (p • TwoDimAlg.e₂ K))
      (scaleAlgMap (p • TwoDimAlg.e₁ K)) ∧
    ¬ IsOOperatorPair (ex23Bimodule₁ K) (scaleAlgMap (p • TwoDimAlg.e₂ K))
      (scaleAlgMap (p • (TwoDimAlg.e₁ K - TwoDimAlg.e₂ K))) := by
  rw [← scaleAlgMap_zero]
  have h1 : ∀ r s, (r * r ≠ r.c₁ • r) →
      ¬ IsOOperatorPair (ex23Bimodule₁ K) (scaleAlgMap r) (scaleAlgMap s) :=
    scaleAlgMap_not_isOOperatorPair_of_fst
  have h2 : ∀ r s, (s * s ≠ r.c₁ • s) →
      ¬ IsOOperatorPair (ex23Bimodule₁ K) (scaleAlgMap r) (scaleAlgMap s) :=
    scaleAlgMap_not_isOOperatorPair_of_snd
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact h2 0 _ fun h ↦ hp (by simpa using congrArg TwoDimAlg.c₁ h)
  · exact h2 0 _ fun h ↦ hp (by simpa using congrArg TwoDimAlg.c₂ h)
  · exact h2 0 _ fun h ↦ hp (by simpa using congrArg TwoDimAlg.c₁ h)
  · exact h1 _ 0 fun h ↦ hp (by simpa using congrArg TwoDimAlg.c₂ h)
  · exact h1 _ _ fun h ↦ hp (by simpa using congrArg TwoDimAlg.c₂ h)
  · exact h1 _ _ fun h ↦ hp (by simpa using congrArg TwoDimAlg.c₂ h)
  · exact h1 _ _ fun h ↦ hp (by simpa using congrArg TwoDimAlg.c₂ h)

/-- Unified criterion for the eight uncurved $\mathcal{O}$-operator families on `ex23Bimodule₁`:
for any idempotents $e_r, e_s$ with $e_r.c_1 = 1$, $(x \mapsto x(p e_r), x \mapsto x(p e_s))$ is
an $\mathcal{O}$-operator pair. -/
theorem ex23_1_uncurved_of_idempotent (p : K) {e_r e_s : TwoDimAlg K}
    (hr₁ : e_r.c₁ = 1) (hr_idem : e_r * e_r = e_r) (hs_idem : e_s * e_s = e_s) :
    IsOOperatorPair (ex23Bimodule₁ K) (scaleAlgMap (p • e_r)) (scaleAlgMap (p • e_s)) := by
  rw [← isCurvedOOperator_zero_curv_iff, show (0 : K →ₗ[K] K →ₗ[K] K) = (0 : K) • LinearMap.mul K K
    from by ext; simp]
  refine (isCurvedOOperator_ex23Bimodule₁_iff (p • e_r) (p • e_s) 0).mpr ?_
  simp only [TwoDimAlg.smul_c₁, hr₁, mul_one, add_zero]
  exact ⟨by rw [smul_mul_assoc, mul_smul_comm, hr_idem, smul_smul],
    by rw [smul_mul_assoc, mul_smul_comm, hs_idem, smul_smul]⟩

/-- The eight explicit uncurved $\mathcal{O}$-operator system families on `ex23Bimodule₁`. -/
theorem ex23_1_uncurved_families (p : K) :
    IsOOperatorPair (ex23Bimodule₁ K) (scaleAlgMap (p • TwoDimAlg.e₁ K)) 0 ∧
    IsOOperatorPair (ex23Bimodule₁ K) (scaleAlgMap (p • TwoDimAlg.e₁ K))
      (scaleAlgMap (p • TwoDimAlg.e₂ K)) ∧
    IsOOperatorPair (ex23Bimodule₁ K) (scaleAlgMap (p • TwoDimAlg.e₁ K))
      (scaleAlgMap (p • TwoDimAlg.e₁ K)) ∧
    IsOOperatorPair (ex23Bimodule₁ K) (scaleAlgMap (p • TwoDimAlg.e₁ K))
      (scaleAlgMap (p • (TwoDimAlg.e₁ K - TwoDimAlg.e₂ K))) ∧
    IsOOperatorPair (ex23Bimodule₁ K) (scaleAlgMap (p • (TwoDimAlg.e₁ K - TwoDimAlg.e₂ K))) 0 ∧
    IsOOperatorPair (ex23Bimodule₁ K) (scaleAlgMap (p • (TwoDimAlg.e₁ K - TwoDimAlg.e₂ K)))
      (scaleAlgMap (p • TwoDimAlg.e₂ K)) ∧
    IsOOperatorPair (ex23Bimodule₁ K) (scaleAlgMap (p • (TwoDimAlg.e₁ K - TwoDimAlg.e₂ K)))
      (scaleAlgMap (p • TwoDimAlg.e₁ K)) ∧
    IsOOperatorPair (ex23Bimodule₁ K) (scaleAlgMap (p • (TwoDimAlg.e₁ K - TwoDimAlg.e₂ K)))
      (scaleAlgMap (p • (TwoDimAlg.e₁ K - TwoDimAlg.e₂ K))) := by
  have h0 : (0 : K →ₗ[K] TwoDimAlg K) = scaleAlgMap (p • (0 : TwoDimAlg K)) := by
    rw [smul_zero, scaleAlgMap_zero]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [h0]; exact ex23_1_uncurved_of_idempotent p rfl TwoDimAlg.e₁_mul_e₁ (mul_zero 0)
  · exact ex23_1_uncurved_of_idempotent p rfl TwoDimAlg.e₁_mul_e₁ TwoDimAlg.e₂_mul_e₂
  · exact ex23_1_uncurved_of_idempotent p rfl TwoDimAlg.e₁_mul_e₁ TwoDimAlg.e₁_mul_e₁
  · exact ex23_1_uncurved_of_idempotent p rfl TwoDimAlg.e₁_mul_e₁ TwoDimAlg.e₁_sub_e₂_mul_self
  · rw [h0]; exact ex23_1_uncurved_of_idempotent p (by simp)
      TwoDimAlg.e₁_sub_e₂_mul_self (mul_zero 0)
  · exact ex23_1_uncurved_of_idempotent p (by simp)
      TwoDimAlg.e₁_sub_e₂_mul_self TwoDimAlg.e₂_mul_e₂
  · exact ex23_1_uncurved_of_idempotent p (by simp) TwoDimAlg.e₁_sub_e₂_mul_self TwoDimAlg.e₁_mul_e₁
  · exact ex23_1_uncurved_of_idempotent p (by simp)
      TwoDimAlg.e₁_sub_e₂_mul_self TwoDimAlg.e₁_sub_e₂_mul_self

variable (K) in
/-- Second 1-dimensional bimodule over `TwoDimAlg K` on $K$, determined by
$e_1 \triangleright 1 = e_2 \triangleright 1 = 1 \triangleleft e_1 = 1 \triangleleft e_2 = 1$. -/
def ex23Bimodule₂ : AssocBimodule K (TwoDimAlg K) K where
  lsmul := LinearMap.mk₂ K (fun a v ↦ (a.c₁ + a.c₂) * v)
    (fun _ _ _ ↦ by simp; ring) (fun _ _ _ ↦ by simp; ring)
    (fun _ _ _ ↦ by simp [mul_add]) (fun _ _ _ ↦ by simp; ring)
  rsmul := LinearMap.mk₂ K (fun v a ↦ v * (a.c₁ + a.c₂))
    (fun _ _ _ ↦ by simp [add_mul]) (fun _ _ _ ↦ by simp; ring)
    (fun _ _ _ ↦ by simp; ring) (fun _ _ _ ↦ by simp; ring)
  lsmul_mul' _ _ _ := by simp; ring
  rsmul_lsmul' _ _ _ := by simp; ring
  rsmul_mul' _ _ _ := by simp; ring

@[simp, grind =] lemma ex23Bimodule₂_lsmul (a : TwoDimAlg K) (v : K) :
    (ex23Bimodule₂ K).lsmul a v = (a.c₁ + a.c₂) * v := rfl
@[simp, grind =] lemma ex23Bimodule₂_rsmul (v : K) (a : TwoDimAlg K) :
    (ex23Bimodule₂ K).rsmul v a = v * (a.c₁ + a.c₂) := rfl

/-- Exact criterion for `(scaleAlgMap r, scaleAlgMap s, w • mul)` to form a curved
$\mathcal{O}$-operator system on `ex23Bimodule₂ K`. -/
theorem isCurvedOOperator_ex23Bimodule₂_iff (r s : TwoDimAlg K) (w : K) :
    IsCurvedOOperator (ex23Bimodule₂ K) (scaleAlgMap r) (scaleAlgMap s)
        (w • LinearMap.mul K K) ↔
      r * r = (r.c₁ + r.c₂ + (s.c₁ + s.c₂) + w) • r ∧
        s * s = (r.c₁ + r.c₂ + (s.c₁ + s.c₂) + w) • s := by
  constructor
  · rintro ⟨hL, hR⟩
    have h1 := hL 1 1; have h2 := hR 1 1
    simp only [scaleAlgMap_apply, one_smul, ex23Bimodule₂_lsmul, ex23Bimodule₂_rsmul,
      one_mul, mul_one, LinearMap.smul_apply, LinearMap.mul_apply', smul_eq_mul] at h1 h2
    exact ⟨h1, h2⟩
  · rintro ⟨hr, hs⟩
    refine ⟨fun x y ↦ ?_, fun x y ↦ ?_⟩ <;>
      simp only [scaleAlgMap_apply, ex23Bimodule₂_lsmul, TwoDimAlg.smul_c₁, TwoDimAlg.smul_c₂,
        ex23Bimodule₂_rsmul, LinearMap.smul_apply, LinearMap.mul_apply', smul_eq_mul]
    · rw [twoDimAlg_smul_mul_smul_eq r hr]; congr 1; ring
    · rw [twoDimAlg_smul_mul_smul_eq s hs]; congr 1; ring

private lemma scaleAlgMap_b2_not_isOOperatorPair_of_fst (r s : TwoDimAlg K)
    (h : r * r ≠ (r.c₁ + r.c₂ + (s.c₁ + s.c₂)) • r) :
    ¬ IsOOperatorPair (ex23Bimodule₂ K) (scaleAlgMap r) (scaleAlgMap s) := by
  intro ⟨hL, _⟩; apply h
  simpa only [scaleAlgMap_apply, one_smul, ex23Bimodule₂_lsmul, ex23Bimodule₂_rsmul,
    one_mul, mul_one] using hL 1 1

private lemma scaleAlgMap_b2_not_isOOperatorPair_of_snd (r s : TwoDimAlg K)
    (h : s * s ≠ (r.c₁ + r.c₂ + (s.c₁ + s.c₂)) • s) :
    ¬ IsOOperatorPair (ex23Bimodule₂ K) (scaleAlgMap r) (scaleAlgMap s) := by
  intro ⟨_, hR⟩; apply h
  simpa only [scaleAlgMap_apply, one_smul, ex23Bimodule₂_lsmul, ex23Bimodule₂_rsmul,
    one_mul, mul_one] using hR 1 1

private lemma two_mul_eq_self_absurd {p : K} (hp : p * p ≠ 0) (h : p * p = (p + p) * p) :
    False :=
  hp (calc p * p = (p + p) * p - p * p := by ring
    _ = 0 := by rw [← h, sub_self])

/-- All seven explicit curved $\mathcal{O}$-operator families on `ex23Bimodule₂`. -/
theorem ex23_2_curved_families (p : K) :
    IsCurvedOOperator (ex23Bimodule₂ K) 0
      (scaleAlgMap (p • (TwoDimAlg.e₁ K - TwoDimAlg.e₂ K))) (p • LinearMap.mul K K) ∧
    IsCurvedOOperator (ex23Bimodule₂ K) (scaleAlgMap (p • TwoDimAlg.e₂ K))
      (scaleAlgMap (p • TwoDimAlg.e₂ K)) ((-p) • LinearMap.mul K K) ∧
    IsCurvedOOperator (ex23Bimodule₂ K) (scaleAlgMap (p • TwoDimAlg.e₂ K))
      (scaleAlgMap (p • TwoDimAlg.e₁ K)) ((-p) • LinearMap.mul K K) ∧
    IsCurvedOOperator (ex23Bimodule₂ K) (scaleAlgMap (p • TwoDimAlg.e₁ K))
      (scaleAlgMap (p • TwoDimAlg.e₂ K)) ((-p) • LinearMap.mul K K) ∧
    IsCurvedOOperator (ex23Bimodule₂ K) (scaleAlgMap (p • TwoDimAlg.e₁ K))
      (scaleAlgMap (p • TwoDimAlg.e₁ K)) ((-p) • LinearMap.mul K K) ∧
    IsCurvedOOperator (ex23Bimodule₂ K)
      (scaleAlgMap (p • (TwoDimAlg.e₁ K - TwoDimAlg.e₂ K))) 0 (p • LinearMap.mul K K) ∧
    IsCurvedOOperator (ex23Bimodule₂ K)
      (scaleAlgMap (p • (TwoDimAlg.e₁ K - TwoDimAlg.e₂ K)))
      (scaleAlgMap (p • (TwoDimAlg.e₁ K - TwoDimAlg.e₂ K))) (p • LinearMap.mul K K) := by
  rw [← scaleAlgMap_zero]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    exact (isCurvedOOperator_ex23Bimodule₂_iff _ _ _).mpr ⟨by simp, by simp⟩

/-- None of the seven curved families on `ex23Bimodule₂` is an uncurved $\mathcal{O}$-operator
system whenever $p^2 \ne 0$. -/
theorem ex23_2_curved_families_not_uncurved {p : K} (hp : p * p ≠ 0) :
    ¬ IsOOperatorPair (ex23Bimodule₂ K) 0 (scaleAlgMap (p • (TwoDimAlg.e₁ K - TwoDimAlg.e₂ K))) ∧
    ¬ IsOOperatorPair (ex23Bimodule₂ K) (scaleAlgMap (p • TwoDimAlg.e₂ K))
      (scaleAlgMap (p • TwoDimAlg.e₂ K)) ∧
    ¬ IsOOperatorPair (ex23Bimodule₂ K) (scaleAlgMap (p • TwoDimAlg.e₂ K))
      (scaleAlgMap (p • TwoDimAlg.e₁ K)) ∧
    ¬ IsOOperatorPair (ex23Bimodule₂ K) (scaleAlgMap (p • TwoDimAlg.e₁ K))
      (scaleAlgMap (p • TwoDimAlg.e₂ K)) ∧
    ¬ IsOOperatorPair (ex23Bimodule₂ K) (scaleAlgMap (p • TwoDimAlg.e₁ K))
      (scaleAlgMap (p • TwoDimAlg.e₁ K)) ∧
    ¬ IsOOperatorPair (ex23Bimodule₂ K)
      (scaleAlgMap (p • (TwoDimAlg.e₁ K - TwoDimAlg.e₂ K))) 0 ∧
    ¬ IsOOperatorPair (ex23Bimodule₂ K)
      (scaleAlgMap (p • (TwoDimAlg.e₁ K - TwoDimAlg.e₂ K)))
      (scaleAlgMap (p • (TwoDimAlg.e₁ K - TwoDimAlg.e₂ K))) := by
  rw [← scaleAlgMap_zero]
  have h1 : ∀ r s, (r * r ≠ (r.c₁ + r.c₂ + (s.c₁ + s.c₂)) • r) →
      ¬ IsOOperatorPair (ex23Bimodule₂ K) (scaleAlgMap r) (scaleAlgMap s) :=
    scaleAlgMap_b2_not_isOOperatorPair_of_fst
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact scaleAlgMap_b2_not_isOOperatorPair_of_snd 0 _ fun h ↦
      hp (by simpa using congrArg TwoDimAlg.c₁ h)
  · exact h1 _ _ fun h ↦ two_mul_eq_self_absurd hp (by simpa using congrArg TwoDimAlg.c₂ h)
  · exact h1 _ _ fun h ↦ two_mul_eq_self_absurd hp (by simpa using congrArg TwoDimAlg.c₂ h)
  · exact h1 _ _ fun h ↦ two_mul_eq_self_absurd hp (by simpa using congrArg TwoDimAlg.c₁ h)
  · exact h1 _ _ fun h ↦ two_mul_eq_self_absurd hp (by simpa using congrArg TwoDimAlg.c₁ h)
  · exact h1 _ 0 fun h ↦ hp (by simpa using congrArg TwoDimAlg.c₁ h)
  · exact h1 _ _ fun h ↦ hp (by simpa using congrArg TwoDimAlg.c₁ h)

variable (K) in
/-- 2-dimensional bimodule over `TwoDimAlg K` on $K \times K$, where each basis vector $v_i$
satisfies $e_j \triangleright v_i = v_i \triangleleft e_j = v_i$. -/
def ex23Bimodule₃ : AssocBimodule K (TwoDimAlg K) (K × K) where
  lsmul := LinearMap.mk₂ K (fun a v ↦ ((a.c₁ + a.c₂) * v.1, (a.c₁ + a.c₂) * v.2))
    (fun _ _ _ ↦ by ext <;> simp <;> ring) (fun _ _ _ ↦ by ext <;> simp <;> ring)
    (fun _ _ _ ↦ by ext <;> simp [mul_add]) (fun _ _ _ ↦ by ext <;> simp <;> ring)
  rsmul := LinearMap.mk₂ K (fun v a ↦ (v.1 * (a.c₁ + a.c₂), v.2 * (a.c₁ + a.c₂)))
    (fun _ _ _ ↦ by ext <;> simp [add_mul]) (fun _ _ _ ↦ by ext <;> simp <;> ring)
    (fun _ _ _ ↦ by ext <;> simp <;> ring) (fun _ _ _ ↦ by ext <;> simp <;> ring)
  lsmul_mul' _ _ _ := by ext <;> simp <;> ring
  rsmul_lsmul' _ _ _ := by ext <;> simp <;> ring
  rsmul_mul' _ _ _ := by ext <;> simp <;> ring

@[simp, grind =] lemma ex23Bimodule₃_lsmul (a : TwoDimAlg K) (v : K × K) :
    (ex23Bimodule₃ K).lsmul a v = ((a.c₁ + a.c₂) * v.1, (a.c₁ + a.c₂) * v.2) := rfl
@[simp, grind =] lemma ex23Bimodule₃_rsmul (v : K × K) (a : TwoDimAlg K) :
    (ex23Bimodule₃ K).rsmul v a = (v.1 * (a.c₁ + a.c₂), v.2 * (a.c₁ + a.c₂)) := rfl

/-- First operator $R$ in the 2-dimensional example: $R(v_1) = 0$, $R(v_2) = p_1 e_1$. -/
def ex23R₃ (p₁ : K) : K × K →ₗ[K] TwoDimAlg K where
  toFun v := (p₁ * v.2) • TwoDimAlg.e₁ K
  map_add' _ _ := by ext <;> simp [mul_add]
  map_smul' _ _ := by ext <;> simp [mul_left_comm]
@[simp, grind =] lemma ex23R₃_apply (p₁ : K) (v : K × K) :
    ex23R₃ p₁ v = (p₁ * v.2) • TwoDimAlg.e₁ K := rfl

/-- Second operator $S$ in the 2-dimensional example:
$S(v_1) = p_2(e_1 - e_2)$, $S(v_2) = p_1 e_2$. -/
def ex23S₃ (p₁ p₂ : K) : K × K →ₗ[K] TwoDimAlg K where
  toFun v := (p₂ * v.1) • (TwoDimAlg.e₁ K - TwoDimAlg.e₂ K) + (p₁ * v.2) • TwoDimAlg.e₂ K
  map_add' _ _ := by ext <;> simp <;> ring
  map_smul' _ _ := by ext <;> simp <;> ring
@[simp, grind =] lemma ex23S₃_apply (p₁ p₂ : K) (v : K × K) :
    ex23S₃ p₁ p₂ v =
      (p₂ * v.1) • (TwoDimAlg.e₁ K - TwoDimAlg.e₂ K) + (p₁ * v.2) • TwoDimAlg.e₂ K := rfl

/-- Bilinear curvature $\omega$ in the 2-dimensional example:
$\omega(v_1, v_1) = p_2 v_1$, $\omega(v_1, v_2) = -p_1 v_1$,
$\omega(v_2, v_1) = -p_1 v_1$, $\omega(v_2, v_2) = -p_1 v_2$. -/
def ex23Curv₃ (p₁ p₂ : K) : K × K →ₗ[K] K × K →ₗ[K] K × K :=
  LinearMap.mk₂ K
    (fun x y ↦ (p₂ * x.1 * y.1 - p₁ * x.1 * y.2 - p₁ * x.2 * y.1, -(p₁ * x.2 * y.2)))
    (fun _ _ _ ↦ by ext <;> (simp; ring)) (fun _ _ _ ↦ by ext <;> (simp; ring))
    (fun _ _ _ ↦ by ext <;> (simp; ring)) (fun _ _ _ ↦ by ext <;> (simp; ring))
@[simp, grind =] lemma ex23Curv₃_apply (p₁ p₂ : K) (x y : K × K) :
    ex23Curv₃ p₁ p₂ x y =
      (p₂ * x.1 * y.1 - p₁ * x.1 * y.2 - p₁ * x.2 * y.1, -(p₁ * x.2 * y.2)) := rfl

/-- The 2-dimensional triple `(ex23R₃ p₁, ex23S₃ p₁ p₂, ex23Curv₃ p₁ p₂)` is a curved
$\mathcal{O}$-operator system on `ex23Bimodule₃ K` for all parameters $p_1, p_2 \in K$. -/
theorem isCurvedOOperator_ex23_3 (p₁ p₂ : K) :
    IsCurvedOOperator (ex23Bimodule₃ K) (ex23R₃ p₁) (ex23S₃ p₁ p₂) (ex23Curv₃ p₁ p₂) := by
  refine ⟨fun x y ↦ ?_, fun x y ↦ ?_⟩ <;> ext <;> simp <;> ring

/-- The 2-dimensional curved $\mathcal{O}$-operator system `(ex23R₃ p₁, ex23S₃ p₁ p₂)` is not an
uncurved $\mathcal{O}$-operator system whenever $p_1^2 \ne 0$ or $p_2^2 \ne 0$. -/
theorem not_isOOperatorPair_ex23_3 {p₁ p₂ : K} (h : p₁ * p₁ ≠ 0 ∨ p₂ * p₂ ≠ 0) :
    ¬ IsOOperatorPair (ex23Bimodule₃ K) (ex23R₃ p₁) (ex23S₃ p₁ p₂) := by
  rintro ⟨hL, hR⟩
  rcases h with hp₁ | hp₂
  · have hc : p₁ * p₁ = p₁ * (p₁ + 1 * (0 * (0 - 1) + p₁)) := by
      simpa only [ex23R₃_apply, ex23S₃_apply, ex23Bimodule₃_lsmul, ex23Bimodule₃_rsmul,
        TwoDimAlg.mul_c₁, TwoDimAlg.smul_c₁, TwoDimAlg.smul_c₂, TwoDimAlg.e₁_c₁, TwoDimAlg.e₁_c₂,
        TwoDimAlg.e₂_c₁, TwoDimAlg.e₂_c₂, TwoDimAlg.add_c₁, TwoDimAlg.add_c₂,
        TwoDimAlg.sub_c₁, TwoDimAlg.sub_c₂, Prod.snd_add, mul_zero, mul_one, zero_add, add_zero,
        sub_zero] using congrArg TwoDimAlg.c₁ (hL (0, 1) (0, 1))
    exact hp₁ (calc p₁ * p₁ = p₁ * (p₁ + 1 * (0 * (0 - 1) + p₁)) - p₁ * p₁ := by ring
      _ = 0 := by rw [← hc, sub_self])
  · have hc : p₂ * p₂ = p₂ * (0 + 1 * (p₂ + p₂ * (0 - 1))) := by
      simpa only [ex23R₃_apply, ex23S₃_apply, ex23Bimodule₃_lsmul, ex23Bimodule₃_rsmul,
        TwoDimAlg.mul_c₁, TwoDimAlg.smul_c₁, TwoDimAlg.smul_c₂, TwoDimAlg.e₁_c₁, TwoDimAlg.e₁_c₂,
        TwoDimAlg.e₂_c₁, TwoDimAlg.e₂_c₂, TwoDimAlg.add_c₁, TwoDimAlg.add_c₂,
        TwoDimAlg.sub_c₁, TwoDimAlg.sub_c₂, Prod.fst_add, mul_zero, mul_one, add_zero, sub_zero,
        zero_mul] using congrArg TwoDimAlg.c₁ (hR (1, 0) (1, 0))
    exact hp₂ (hc.trans (by ring))

/-- Bundled curved $\mathcal{O}$-operator realization of the first family on `ex23Bimodule₂`. -/
def ex23CurvedOp₂ (p : K) : CurvedOOperator K (TwoDimAlg K) K (ex23Bimodule₂ K) :=
  CurvedOOperator.ofIsCurvedOOperator 0 (scaleAlgMap (p • (TwoDimAlg.e₁ K - TwoDimAlg.e₂ K)))
    (p • LinearMap.mul K K) (ex23_2_curved_families p).1
/-- Bundled curved $\mathcal{O}$-operator realization of the 2-dimensional family on
`ex23Bimodule₃`. -/
def ex23CurvedOp₃ (p₁ p₂ : K) : CurvedOOperator K (TwoDimAlg K) (K × K) (ex23Bimodule₃ K) :=
  CurvedOOperator.ofIsCurvedOOperator (ex23R₃ p₁) (ex23S₃ p₁ p₂) (ex23Curv₃ p₁ p₂)
    (isCurvedOOperator_ex23_3 p₁ p₂)
/-- First-coordinate injection $x \mapsto (x, 0)$ as a nontrivial bimodule homomorphism from
`ex23Bimodule₂ K` into `ex23Bimodule₃ K`. -/
def ex23InlBimoduleHom : BimoduleHom (ex23Bimodule₂ K) (ex23Bimodule₃ K) :=
  BimoduleHom.ofIsBimoduleHom (LinearMap.inl K K K)
    ⟨fun a x ↦ by ext <;> simp, fun x a ↦ by ext <;> simp⟩
@[simp, grind =]
lemma ex23InlBimoduleHom_apply (x : K) : (ex23InlBimoduleHom : K → K × K) x = (x, 0) := rfl

/-- Nontrivial morphism embedding `ex23CurvedOp₂ p` into `ex23CurvedOp₃ 0 p` via the identity
algebra map and the first-coordinate injection $x \mapsto (x, 0)$. -/
def ex23InlCurvedOOperatorHom (p : K) :
    CurvedOOperatorHom (ex23CurvedOp₂ p) (ex23CurvedOp₃ (0 : K) p) :=
  CurvedOOperatorHom.ofIsCurvedOOperatorHom (NonUnitalAlgHom.id K (TwoDimAlg K))
    (LinearMap.inl K K K)
    ⟨ex23InlBimoduleHom.isBimoduleHom,
     by ext <;> simp [ex23CurvedOp₂, ex23CurvedOp₃],
     by ext <;> simp [ex23CurvedOp₂, ex23CurvedOp₃],
     fun x y ↦ by ext <;> simp [ex23CurvedOp₂, ex23CurvedOp₃]; ring⟩

/-- Separation witness for morphisms (Definition 3.1): on the first curved family of
`ex23Bimodule₁` with $p = 1$, the identity pair $(\mathrm{id}_A, \mathrm{id}_K)$ satisfies
`IsCurvedOOperatorHom` whereas `IsStrictCurvedOOperatorHom` fails over any nontrivial commutative
ring $K$. -/
theorem ex23_id_hom_not_strict [Nontrivial K] :
    IsCurvedOOperatorHom (ex23Bimodule₁ K) (ex23Bimodule₁ K)
      0 (scaleAlgMap (TwoDimAlg.e₁ K)) (LinearMap.mul K K)
      0 (scaleAlgMap (TwoDimAlg.e₁ K)) (LinearMap.mul K K)
      (NonUnitalAlgHom.id K (TwoDimAlg K)) LinearMap.id ∧
    ¬ IsStrictCurvedOOperatorHom (ex23Bimodule₁ K) (ex23Bimodule₁ K)
      0 (scaleAlgMap (TwoDimAlg.e₁ K)) (LinearMap.mul K K)
      0 (scaleAlgMap (TwoDimAlg.e₁ K)) (LinearMap.mul K K)
      (NonUnitalAlgHom.id K (TwoDimAlg K)) LinearMap.id := by
  refine ⟨isCurvedOOperatorHom_id _ _ _ _, ?_⟩
  rw [isStrictCurvedOOperatorHom_id_iff_eq]
  intro h
  have h1 := congrArg TwoDimAlg.c₁ (DFunLike.congr_fun h (1 : K))
  simp only [LinearMap.zero_apply, TwoDimAlg.zero_c₁, scaleAlgMap_apply, one_smul,
    TwoDimAlg.e₁_c₁] at h1
  exact zero_ne_one h1

end ExplicitTwoDimFamilies

end Papers.arxiv_1710_05232
