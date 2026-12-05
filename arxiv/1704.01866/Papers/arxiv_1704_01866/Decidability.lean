module

public import Papers.arxiv_1704_01866.Completeness
public import Papers.arxiv_1704_01866.Coding
public import Mathlib.Computability.RE
public import TauCeti.Computability.RE

/-!
# Decidability of $\mathsf{InqI}$ (Section 4.2, Corollary 4.11)

Constructive computability formalization of Corollary 4.11 in Section 4.2 of Ciardelli, Iemhoff,
and Yang (*Questions and dependency in intuitionistic logic*, `arXiv:1704.01866v1`, line 1779):
*$\mathsf{InqI}$ is decidable.*

Using the canonical Gödel numbering `Primcodable (Formula ℕ)` and code-level proof/resolution
checkers from `Papers.arxiv_1704_01866.Coding`, we establish `ComputablePred (Valid.{0, 0} :
Formula ℕ → Prop)` via Post's theorem (`ComputablePred.computable_iff_re_compl_re'`):

1. **Co-c.e. (refutability is c.e.)**: By the finite model property (`finite_model_property`),
   $\not\models_{\mathsf{InqI}} \varphi$ holds iff there exists a finite partially ordered Kripke
   model on `Fin k` (coded by a finite relation bitmask and valuation list) and a team bitmask
   `t < 2 ^ k` on which a primitive-recursive Boolean evaluator `evalCodeMask` evaluates $\varphi$
   to `false`. Unbounded search over finite models (`ComputablePred.rePred_exists`) makes
   `fun φ ↦ ¬ Valid φ` recursively enumerable (`rePred_not_valid`).
2. **c.e. (validity is c.e.)**: By the inquisitive normal form (`valid_iff_exists_mem_resolutions`)
   and conservativity over $\mathsf{IPL}$ (`entails_ofIntFormula_iff_ipl`),
   $\models_{\mathsf{InqI}} \varphi$ holds iff some resolution $\alpha \in \mathcal{R}(\varphi)$
   has a finite Hilbert proof in `IntProvable ∅` verified by `isHilbertProof`. Unbounded search
   over finite Hilbert proof lists makes `Valid` recursively enumerable (`rePred_valid`).
3. **Decidability (`computablePred_valid`)**: Combining `rePred_valid` and `rePred_not_valid` via
   Post's theorem yields `ComputablePred (Valid.{0, 0} : Formula ℕ → Prop)`, together with an
   explicit computable decision function `∃ f : Formula ℕ → Bool, Computable f ∧ ∀ φ, f φ = true ↔
   Valid.{0, 0} φ`.

## Main declarations

- `Papers.arxiv_1704_01866.Decidability.evalCodeMask`,
  `Papers.arxiv_1704_01866.Decidability.modelOfMask`,
  `Papers.arxiv_1704_01866.Decidability.evalCodeMask_iff_supports`: primitive-recursive finite
  Kripke team model checker and its soundness/completeness with respect to `Supports`.
- `Papers.arxiv_1704_01866.Decidability.rePred_not_valid`: refutability `¬ Valid` is recursively
  enumerable (`REPred`).
- `Papers.arxiv_1704_01866.Decidability.rePred_valid`: validity `Valid` is recursively enumerable
  (`REPred`).
- `Papers.arxiv_1704_01866.Decidability.computablePred_valid`,
  `Papers.arxiv_1704_01866.Decidability.exists_computable_decider_valid`: decidability of
  $\mathsf{InqI}$ (`ComputablePred Valid`).

## Source correspondence

Corresponds to `QDilL_arXiv.tex` (`arXiv:1704.01866v1`), Section 4.2, Corollary 4.11 (line 1779):
- $\mathsf{InqI}$ is decidable: `computablePred_valid`, `exists_computable_decider_valid`.
-/

@[expose] public section

namespace Papers.arxiv_1704_01866
namespace Decidability

/-! ### Part 1: Co-c.e. (Finite Model Refutability via Bitmask Teams) -/

/-- Check whether `rel` (bitmask of pairs `(i, j)` coded at `i * k + j`) encodes a partial order
on `Fin k` (reflexive, antisymmetric, transitive). -/
def isPartialOrderMask (k rel : ℕ) : Bool :=
  (List.range k).all fun i ↦
    rel.testBit (i * k + i) &&
    (List.range k).all fun j ↦
      (!(rel.testBit (i * k + j) && rel.testBit (j * k + i)) || (i == j)) &&
      (List.range k).all fun m ↦
        (!(rel.testBit (i * k + j) && rel.testBit (j * k + m)) || rel.testBit (i * k + m))

/-- Check whether a valuation list `vals : List ℕ` (where `vals[p]?` is the bitmask of worlds
making atom `p` true) is persistent with respect to `(k, rel)`. -/
def isPersistentVal (k rel : ℕ) (vals : List ℕ) : Bool :=
  vals.all fun vm ↦
    (List.range k).all fun i ↦
      (List.range k).all fun j ↦
        (!(rel.testBit (i * k + j) && vm.testBit i) || vm.testBit j)

/-- Union check on bitmasks over `Fin k`: `t` equals `t₁ ∪ t₂` on `0 .. k - 1`. -/
def unionEqMask (k t t₁ t₂ : ℕ) : Bool :=
  (List.range k).all fun i ↦ t.testBit i == (t₁.testBit i || t₂.testBit i)

/-- Empty check on bitmask over `Fin k`: no `i < k` is set in `t`. -/
def isEmptyMask (k t : ℕ) : Bool :=
  (List.range k).all fun i ↦ !t.testBit i

/-- Upward closure bitmask check: `s ⊆ R[t]` on `Fin k`. -/
def subUpwardMask (k rel t s : ℕ) : Bool :=
  (List.range k).all fun v ↦
    !s.testBit v || (List.range k).any fun w ↦ t.testBit w && rel.testBit (w * k + v)

/-- Primitive-recursive finite Kripke team evaluator on formula codes `c : ℕ` (evaluating all
teams `t < 2 ^ k` simultaneously via strong recursion on the formula code `c`).
Returns `true` at index `t` iff team bitmask `t` supports formula code `c` in `(k, rel, vals)`. -/
def evalCodeMask (k rel : ℕ) (vals : List ℕ) (c : ℕ) : List Bool :=
  if hc : c = 0 then (List.range (2 ^ k)).map fun t ↦ isEmptyMask k t
  else
    have _h1 : (c / 6).unpair.1 < c := by have := Nat.unpair_left_le (c / 6); omega
    have _h2 : (c / 6).unpair.2 < c := by have := Nat.unpair_right_le (c / 6); omega
    let r := c % 6
    if r == 0 then (List.range (2 ^ k)).map fun t ↦ isEmptyMask k t
    else if r == 1 then
      let vm := (vals[c / 6]?).getD 0
      (List.range (2 ^ k)).map fun t ↦ (List.range k).all fun w ↦ !t.testBit w || vm.testBit w
    else if r == 2 then
      let e1 := evalCodeMask k rel vals (c / 6).unpair.1
      let e2 := evalCodeMask k rel vals (c / 6).unpair.2
      (List.range (2 ^ k)).map fun t ↦ (e1[t]?.getD false) && (e2[t]?.getD false)
    else if r == 3 then
      let e1 := evalCodeMask k rel vals (c / 6).unpair.1
      let e2 := evalCodeMask k rel vals (c / 6).unpair.2
      (List.range (2 ^ k)).map fun t ↦
        (List.range (2 ^ k)).any fun t₁ ↦
          (List.range (2 ^ k)).any fun t₂ ↦
            unionEqMask k t t₁ t₂ && (e1[t₁]?.getD false) && (e2[t₂]?.getD false)
    else if r == 4 then
      let e1 := evalCodeMask k rel vals (c / 6).unpair.1
      let e2 := evalCodeMask k rel vals (c / 6).unpair.2
      (List.range (2 ^ k)).map fun t ↦
        (List.range (2 ^ k)).all fun t' ↦
          !(subUpwardMask k rel t t' && (e1[t']?.getD false)) || (e2[t']?.getD false)
    else
      let e1 := evalCodeMask k rel vals (c / 6).unpair.1
      let e2 := evalCodeMask k rel vals (c / 6).unpair.2
      (List.range (2 ^ k)).map fun t ↦ (e1[t]?.getD false) || (e2[t]?.getD false)
termination_by c

private theorem primrec_isPartialOrderMask : Primrec₂ isPartialOrderMask := by
  have hinner2 : Primrec₂ fun (q : ((ℕ × ℕ) × ℕ) × ℕ) (m : ℕ) ↦
      !(q.1.1.2.testBit (q.1.2 * q.1.1.1 + q.2) && q.1.1.2.testBit (q.2 * q.1.1.1 + m)) ||
        q.1.1.2.testBit (q.1.2 * q.1.1.1 + m) := by
    have hk : Primrec fun r : (((ℕ × ℕ) × ℕ) × ℕ) × ℕ ↦ r.1.1.1.1 :=
      Primrec.fst.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))
    have hrel : Primrec fun r : (((ℕ × ℕ) × ℕ) × ℕ) × ℕ ↦ r.1.1.1.2 :=
      Primrec.snd.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))
    have hi : Primrec fun r : (((ℕ × ℕ) × ℕ) × ℕ) × ℕ ↦ r.1.1.2 :=
      Primrec.snd.comp (Primrec.fst.comp Primrec.fst)
    have hj : Primrec fun r : (((ℕ × ℕ) × ℕ) × ℕ) × ℕ ↦ r.1.2 :=
      Primrec.snd.comp Primrec.fst
    have hm : Primrec fun r : (((ℕ × ℕ) × ℕ) × ℕ) × ℕ ↦ r.2 := Primrec.snd
    have hij := Primrec.nat_testBit.comp hrel (Primrec.nat_add.comp (Primrec.nat_mul.comp hi hk) hj)
    have hjm := Primrec.nat_testBit.comp hrel (Primrec.nat_add.comp (Primrec.nat_mul.comp hj hk) hm)
    have him := Primrec.nat_testBit.comp hrel (Primrec.nat_add.comp (Primrec.nat_mul.comp hi hk) hm)
    exact (Primrec.or.comp (Primrec.not.comp (Primrec.and.comp hij hjm)) him).to₂
  have hinner1 : Primrec₂ fun (p : (ℕ × ℕ) × ℕ) (j : ℕ) ↦
      (!(p.1.2.testBit (p.2 * p.1.1 + j) && p.1.2.testBit (j * p.1.1 + p.2)) || (p.2 == j)) &&
      (List.range p.1.1).all fun m ↦
        !(p.1.2.testBit (p.2 * p.1.1 + j) && p.1.2.testBit (j * p.1.1 + m)) ||
          p.1.2.testBit (p.2 * p.1.1 + m) := by
    have hk : Primrec fun q : ((ℕ × ℕ) × ℕ) × ℕ ↦ q.1.1.1 :=
      Primrec.fst.comp (Primrec.fst.comp Primrec.fst)
    have hrel : Primrec fun q : ((ℕ × ℕ) × ℕ) × ℕ ↦ q.1.1.2 :=
      Primrec.snd.comp (Primrec.fst.comp Primrec.fst)
    have hi : Primrec fun q : ((ℕ × ℕ) × ℕ) × ℕ ↦ q.1.2 := Primrec.snd.comp Primrec.fst
    have hj : Primrec fun q : ((ℕ × ℕ) × ℕ) × ℕ ↦ q.2 := Primrec.snd
    have hij := Primrec.nat_testBit.comp hrel (Primrec.nat_add.comp (Primrec.nat_mul.comp hi hk) hj)
    have hji := Primrec.nat_testBit.comp hrel (Primrec.nat_add.comp (Primrec.nat_mul.comp hj hk) hi)
    have hanti := Primrec.or.comp (Primrec.not.comp (Primrec.and.comp hij hji))
      (Primrec.beq.comp hi hj)
    have htrans := primrec_list_all (Primrec.list_range.comp hk) hinner2
    exact (Primrec.and.comp hanti htrans).to₂
  have houter : Primrec₂ fun (cfg : ℕ × ℕ) (i : ℕ) ↦
      cfg.2.testBit (i * cfg.1 + i) &&
      (List.range cfg.1).all fun j ↦
        (!(cfg.2.testBit (i * cfg.1 + j) && cfg.2.testBit (j * cfg.1 + i)) || (i == j)) &&
        (List.range cfg.1).all fun m ↦
          !(cfg.2.testBit (i * cfg.1 + j) && cfg.2.testBit (j * cfg.1 + m)) ||
            cfg.2.testBit (i * cfg.1 + m) := by
    have hrefl : Primrec fun p : (ℕ × ℕ) × ℕ ↦ p.1.2.testBit (p.2 * p.1.1 + p.2) :=
      Primrec.nat_testBit.comp (Primrec.snd.comp Primrec.fst)
        (Primrec.nat_add.comp (Primrec.nat_mul.comp Primrec.snd (Primrec.fst.comp Primrec.fst))
          Primrec.snd)
    have hallj := primrec_list_all (Primrec.list_range.comp (Primrec.fst.comp Primrec.fst)) hinner1
    exact (Primrec.and.comp hrefl hallj).to₂
  exact (primrec_list_all (Primrec.list_range.comp Primrec.fst) houter).to₂

private theorem primrec_isPersistentVal :
    Primrec fun p : (ℕ × ℕ) × List ℕ ↦ isPersistentVal p.1.1 p.1.2 p.2 := by
  have hj_pred : Primrec₂ fun (r : (((ℕ × ℕ) × List ℕ) × ℕ) × ℕ) (j : ℕ) ↦
      !(r.1.1.1.2.testBit (r.2 * r.1.1.1.1 + j) && r.1.2.testBit r.2) || r.1.2.testBit j := by
    have hrel : Primrec fun q : ((((ℕ × ℕ) × List ℕ) × ℕ) × ℕ) × ℕ ↦
        q.1.1.1.1.2.testBit (q.1.2 * q.1.1.1.1.1 + q.2) :=
      Primrec.nat_testBit.comp
        (Primrec.snd.comp (Primrec.fst.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))))
        (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.snd.comp Primrec.fst)
          (Primrec.fst.comp (Primrec.fst.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)))))
          Primrec.snd)
    have hvi : Primrec fun q : ((((ℕ × ℕ) × List ℕ) × ℕ) × ℕ) × ℕ ↦ q.1.1.2.testBit q.1.2 :=
      Primrec.nat_testBit.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))
        (Primrec.snd.comp Primrec.fst)
    have hvj : Primrec fun q : ((((ℕ × ℕ) × List ℕ) × ℕ) × ℕ) × ℕ ↦ q.1.1.2.testBit q.2 :=
      Primrec.nat_testBit.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst)) Primrec.snd
    exact (Primrec.or.comp (Primrec.not.comp (Primrec.and.comp hrel hvi)) hvj).to₂
  have hi_pred : Primrec₂ fun (q : ((ℕ × ℕ) × List ℕ) × ℕ) (i : ℕ) ↦
      (List.range q.1.1.1).all fun j ↦
        !(q.1.1.2.testBit (i * q.1.1.1 + j) && q.2.testBit i) || q.2.testBit j :=
    (primrec_list_all
      (Primrec.list_range.comp (Primrec.fst.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))))
      hj_pred).to₂
  have hvm_pred : Primrec₂ fun (p : (ℕ × ℕ) × List ℕ) (vm : ℕ) ↦
      (List.range p.1.1).all fun i ↦
        (List.range p.1.1).all fun j ↦
          !(p.1.2.testBit (i * p.1.1 + j) && vm.testBit i) || vm.testBit j :=
    (primrec_list_all
      (Primrec.list_range.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)))
      hi_pred).to₂
  exact primrec_list_all Primrec.snd hvm_pred

private theorem primrec_isEmptyMask : Primrec₂ isEmptyMask :=
  (primrec_list_all (Primrec.list_range.comp Primrec.fst)
    (Primrec.not.comp
      (Primrec.nat_testBit.comp (Primrec.snd.comp Primrec.fst) Primrec.snd)).to₂).to₂

private theorem primrec_unionEqMask :
    Primrec fun p : (ℕ × ℕ) × (ℕ × ℕ) ↦ unionEqMask p.1.1 p.1.2 p.2.1 p.2.2 := by
  have hp : Primrec₂ fun (p : (ℕ × ℕ) × (ℕ × ℕ)) (i : ℕ) ↦
      p.1.2.testBit i == (p.2.1.testBit i || p.2.2.testBit i) := by
    have ht : Primrec fun q : ((ℕ × ℕ) × (ℕ × ℕ)) × ℕ ↦ q.1.1.2.testBit q.2 :=
      Primrec.nat_testBit.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst)) Primrec.snd
    have ht1 : Primrec fun q : ((ℕ × ℕ) × (ℕ × ℕ)) × ℕ ↦ q.1.2.1.testBit q.2 :=
      Primrec.nat_testBit.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.fst)) Primrec.snd
    have ht2 : Primrec fun q : ((ℕ × ℕ) × (ℕ × ℕ)) × ℕ ↦ q.1.2.2.testBit q.2 :=
      Primrec.nat_testBit.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)) Primrec.snd
    exact (Primrec.beq.comp ht (Primrec.or.comp ht1 ht2)).to₂
  exact primrec_list_all (Primrec.list_range.comp (Primrec.fst.comp Primrec.fst)) hp

private theorem primrec_subUpwardMask :
    Primrec fun p : (ℕ × ℕ) × (ℕ × ℕ) ↦ subUpwardMask p.1.1 p.1.2 p.2.1 p.2.2 := by
  have hw_pred : Primrec₂ fun (q : ((ℕ × ℕ) × (ℕ × ℕ)) × ℕ) (w : ℕ) ↦
      q.1.2.1.testBit w && q.1.1.2.testBit (w * q.1.1.1 + q.2) := by
    have htw : Primrec fun r : (((ℕ × ℕ) × (ℕ × ℕ)) × ℕ) × ℕ ↦ r.1.1.2.1.testBit r.2 :=
      Primrec.nat_testBit.comp
        (Primrec.fst.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))) Primrec.snd
    have hr : Primrec fun r : (((ℕ × ℕ) × (ℕ × ℕ)) × ℕ) × ℕ ↦
        r.1.1.1.2.testBit (r.2 * r.1.1.1.1 + r.1.2) :=
      Primrec.nat_testBit.comp
        (Primrec.snd.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)))
        (Primrec.nat_add.comp (Primrec.nat_mul.comp Primrec.snd
          (Primrec.fst.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))))
          (Primrec.snd.comp Primrec.fst))
    exact (Primrec.and.comp htw hr).to₂
  have hv_pred : Primrec₂ fun (p : (ℕ × ℕ) × (ℕ × ℕ)) (v : ℕ) ↦
      !p.2.2.testBit v || (List.range p.1.1).any fun w ↦
        p.2.1.testBit w && p.1.2.testBit (w * p.1.1 + v) := by
    have hsv : Primrec fun q : ((ℕ × ℕ) × (ℕ × ℕ)) × ℕ ↦ q.1.2.2.testBit q.2 :=
      Primrec.nat_testBit.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)) Primrec.snd
    have hany := primrec_list_any
      (Primrec.list_range.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))) hw_pred
    exact (Primrec.or.comp (Primrec.not.comp hsv) hany).to₂
  exact primrec_list_all (Primrec.list_range.comp (Primrec.fst.comp Primrec.fst)) hv_pred

private abbrev EvalCtx := ((ℕ × ℕ) × List ℕ) × List (List Bool)

private theorem primrec_evalCodeMask :
    Primrec₂ fun (cfg : (ℕ × ℕ) × List ℕ) (c : ℕ) ↦ evalCodeMask cfg.1.1 cfg.1.2 cfg.2 c := by
  let g : ((ℕ × ℕ) × List ℕ) → List (List Bool) → Option (List Bool) := fun cfg hist ↦
    let k := cfg.1.1; let rel := cfg.1.2; let vals := cfg.2
    let c := hist.length; let q := c / 6; let r := c % 6
    let e1 := (hist[q.unpair.1]?).getD []
    let e2 := (hist[q.unpair.2]?).getD []
    some (bif c == 0 then
        (List.range (2 ^ k)).map fun t ↦ isEmptyMask k t
      else bif r == 0 then
        (List.range (2 ^ k)).map fun t ↦ isEmptyMask k t
      else bif r == 1 then
        let vm := (vals[q]?).getD 0
        (List.range (2 ^ k)).map fun t ↦ (List.range k).all fun w ↦ !t.testBit w || vm.testBit w
      else bif r == 2 then
        (List.range (2 ^ k)).map fun t ↦ (e1[t]?.getD false) && (e2[t]?.getD false)
      else bif r == 3 then
        (List.range (2 ^ k)).map fun t ↦
          (List.range (2 ^ k)).any fun t₁ ↦
            (List.range (2 ^ k)).any fun t₂ ↦
              unionEqMask k t t₁ t₂ && (e1[t₁]?.getD false) && (e2[t₂]?.getD false)
      else bif r == 4 then
        (List.range (2 ^ k)).map fun t ↦
          (List.range (2 ^ k)).all fun t' ↦
            !(subUpwardMask k rel t t' && (e1[t']?.getD false)) || (e2[t']?.getD false)
      else
        (List.range (2 ^ k)).map fun t ↦ (e1[t]?.getD false) || (e2[t]?.getD false))
  have hg : Primrec₂ g := by
    have hk : Primrec fun p : EvalCtx ↦ p.1.1.1 := Primrec.fst.comp (Primrec.fst.comp Primrec.fst)
    have hrel : Primrec fun p : EvalCtx ↦ p.1.1.2 := Primrec.snd.comp (Primrec.fst.comp Primrec.fst)
    have hvals : Primrec fun p : EvalCtx ↦ p.1.2 := Primrec.snd.comp Primrec.fst
    have hhist : Primrec fun p : EvalCtx ↦ p.2 := Primrec.snd
    have hc : Primrec fun p : EvalCtx ↦ p.2.length := Primrec.list_length.comp hhist
    have hq : Primrec fun p : EvalCtx ↦ p.2.length / 6 := Primrec.nat_div.comp hc (Primrec.const 6)
    have hr : Primrec fun p : EvalCtx ↦ p.2.length % 6 := Primrec.nat_mod.comp hc (Primrec.const 6)
    have he1 : Primrec fun p : EvalCtx ↦ (p.2[(p.2.length / 6).unpair.1]?).getD [] :=
      Primrec.option_getD.comp
        (Primrec.list_getElem?.comp hhist (Primrec.fst.comp (Primrec.unpair.comp hq)))
        (Primrec.const [])
    have he2 : Primrec fun p : EvalCtx ↦ (p.2[(p.2.length / 6).unpair.2]?).getD [] :=
      Primrec.option_getD.comp
        (Primrec.list_getElem?.comp hhist (Primrec.snd.comp (Primrec.unpair.comp hq)))
        (Primrec.const [])
    have hr2k : Primrec fun p : EvalCtx ↦ List.range (2 ^ p.1.1.1) :=
      Primrec.list_range.comp (Primrec.nat_pow.comp (Primrec.const 2) hk)
    have hb0 : Primrec fun p : EvalCtx ↦
        (List.range (2 ^ p.1.1.1)).map fun t ↦ isEmptyMask p.1.1.1 t :=
      Primrec.list_map hr2k (primrec_isEmptyMask.comp (hk.comp Primrec.fst) Primrec.snd).to₂
    have hb1 : Primrec fun p : EvalCtx ↦
        (List.range (2 ^ p.1.1.1)).map fun t ↦ (List.range p.1.1.1).all fun w ↦
          !t.testBit w || ((p.1.2[p.2.length / 6]?).getD 0).testBit w := by
      have hw_pred : Primrec₂ fun (q : EvalCtx × ℕ) (w : ℕ) ↦
          !q.2.testBit w || ((q.1.1.2[q.1.2.length / 6]?).getD 0).testBit w := by
        have hvm : Primrec fun r : (EvalCtx × ℕ) × ℕ ↦ (r.1.1.1.2[r.1.1.2.length / 6]?).getD 0 :=
          Primrec.option_getD.comp
            (Primrec.list_getElem?.comp (hvals.comp (Primrec.fst.comp Primrec.fst))
              (hq.comp (Primrec.fst.comp Primrec.fst))) (Primrec.const 0)
        have htw : Primrec fun r : (EvalCtx × ℕ) × ℕ ↦ r.1.2.testBit r.2 :=
          Primrec.nat_testBit.comp (Primrec.snd.comp Primrec.fst) Primrec.snd
        have hvw : Primrec fun r : (EvalCtx × ℕ) × ℕ ↦
            ((r.1.1.1.2[r.1.1.2.length / 6]?).getD 0).testBit r.2 :=
          Primrec.nat_testBit.comp hvm Primrec.snd
        exact (Primrec.or.comp (Primrec.not.comp htw) hvw).to₂
      have ht_fn : Primrec₂ fun (p : EvalCtx) (t : ℕ) ↦
          (List.range p.1.1.1).all fun w ↦
            !t.testBit w || ((p.1.2[p.2.length / 6]?).getD 0).testBit w :=
        (primrec_list_all (Primrec.list_range.comp (hk.comp Primrec.fst)) hw_pred).to₂
      exact Primrec.list_map hr2k ht_fn
    have hb2 : Primrec fun p : EvalCtx ↦
        (List.range (2 ^ p.1.1.1)).map fun t ↦
          (((p.2[(p.2.length / 6).unpair.1]?).getD [])[t]?.getD false) &&
          (((p.2[(p.2.length / 6).unpair.2]?).getD [])[t]?.getD false) :=
      Primrec.list_map hr2k (Primrec.and.comp
        (Primrec.option_getD.comp (Primrec.list_getElem?.comp (he1.comp Primrec.fst) Primrec.snd)
          (Primrec.const false))
        (Primrec.option_getD.comp (Primrec.list_getElem?.comp (he2.comp Primrec.fst) Primrec.snd)
          (Primrec.const false))).to₂
    have hb3 : Primrec fun p : EvalCtx ↦
        (List.range (2 ^ p.1.1.1)).map fun t ↦
          (List.range (2 ^ p.1.1.1)).any fun t₁ ↦
            (List.range (2 ^ p.1.1.1)).any fun t₂ ↦
              unionEqMask p.1.1.1 t t₁ t₂ &&
              (((p.2[(p.2.length / 6).unpair.1]?).getD [])[t₁]?.getD false) &&
              (((p.2[(p.2.length / 6).unpair.2]?).getD [])[t₂]?.getD false) := by
      have ht2_pred : Primrec₂ fun (r : (EvalCtx × ℕ) × ℕ) (t₂ : ℕ) ↦
          unionEqMask r.1.1.1.1.1 r.1.2 r.2 t₂ &&
          (((r.1.1.2[(r.1.1.2.length / 6).unpair.1]?).getD [])[r.2]?.getD false) &&
          (((r.1.1.2[(r.1.1.2.length / 6).unpair.2]?).getD [])[t₂]?.getD false) := by
        have hctx : Primrec fun s : ((EvalCtx × ℕ) × ℕ) × ℕ ↦ s.1.1.1 :=
          Primrec.fst.comp (Primrec.fst.comp Primrec.fst)
        have ht_s : Primrec fun s : ((EvalCtx × ℕ) × ℕ) × ℕ ↦ s.1.1.2 :=
          Primrec.snd.comp (Primrec.fst.comp Primrec.fst)
        have ht1_s : Primrec fun s : ((EvalCtx × ℕ) × ℕ) × ℕ ↦ s.1.2 :=
          Primrec.snd.comp Primrec.fst
        have hu := primrec_unionEqMask.comp (Primrec.pair
          (Primrec.pair (hk.comp hctx) ht_s) (Primrec.pair ht1_s Primrec.snd))
        have h1 := Primrec.option_getD.comp
          (Primrec.list_getElem?.comp (he1.comp hctx) ht1_s) (Primrec.const false)
        have h2 := Primrec.option_getD.comp
          (Primrec.list_getElem?.comp (he2.comp hctx) Primrec.snd) (Primrec.const false)
        exact (Primrec.and.comp (Primrec.and.comp hu h1) h2).to₂
      have ht1_pred : Primrec₂ fun (q : EvalCtx × ℕ) (t₁ : ℕ) ↦
          (List.range (2 ^ q.1.1.1.1)).any fun t₂ ↦
            unionEqMask q.1.1.1.1 q.2 t₁ t₂ &&
            (((q.1.2[(q.1.2.length / 6).unpair.1]?).getD [])[t₁]?.getD false) &&
            (((q.1.2[(q.1.2.length / 6).unpair.2]?).getD [])[t₂]?.getD false) :=
        (primrec_list_any (hr2k.comp (Primrec.fst.comp Primrec.fst)) ht2_pred).to₂
      have ht_fn : Primrec₂ fun (p : EvalCtx) (t : ℕ) ↦
          (List.range (2 ^ p.1.1.1)).any fun t₁ ↦
            (List.range (2 ^ p.1.1.1)).any fun t₂ ↦
              unionEqMask p.1.1.1 t t₁ t₂ &&
              (((p.2[(p.2.length / 6).unpair.1]?).getD [])[t₁]?.getD false) &&
              (((p.2[(p.2.length / 6).unpair.2]?).getD [])[t₂]?.getD false) :=
        (primrec_list_any (hr2k.comp Primrec.fst) ht1_pred).to₂
      exact Primrec.list_map hr2k ht_fn
    have hb4 : Primrec fun p : EvalCtx ↦
        (List.range (2 ^ p.1.1.1)).map fun t ↦
          (List.range (2 ^ p.1.1.1)).all fun t' ↦
            !(subUpwardMask p.1.1.1 p.1.1.2 t t' &&
              (((p.2[(p.2.length / 6).unpair.1]?).getD [])[t']?.getD false)) ||
            (((p.2[(p.2.length / 6).unpair.2]?).getD [])[t']?.getD false) := by
      have ht'_pred : Primrec₂ fun (q : EvalCtx × ℕ) (t' : ℕ) ↦
          !(subUpwardMask q.1.1.1.1 q.1.1.1.2 q.2 t' &&
            (((q.1.2[(q.1.2.length / 6).unpair.1]?).getD [])[t']?.getD false)) ||
          (((q.1.2[(q.1.2.length / 6).unpair.2]?).getD [])[t']?.getD false) := by
        have hctx : Primrec fun r : (EvalCtx × ℕ) × ℕ ↦ r.1.1 :=
          Primrec.fst.comp Primrec.fst
        have ht_r : Primrec fun r : (EvalCtx × ℕ) × ℕ ↦ r.1.2 :=
          Primrec.snd.comp Primrec.fst
        have hsu := primrec_subUpwardMask.comp (Primrec.pair
          (Primrec.pair (hk.comp hctx) (hrel.comp hctx)) (Primrec.pair ht_r Primrec.snd))
        have h1 := Primrec.option_getD.comp
          (Primrec.list_getElem?.comp (he1.comp hctx) Primrec.snd) (Primrec.const false)
        have h2 := Primrec.option_getD.comp
          (Primrec.list_getElem?.comp (he2.comp hctx) Primrec.snd) (Primrec.const false)
        exact (Primrec.or.comp (Primrec.not.comp (Primrec.and.comp hsu h1)) h2).to₂
      have ht_fn : Primrec₂ fun (p : EvalCtx) (t : ℕ) ↦
          (List.range (2 ^ p.1.1.1)).all fun t' ↦
            !(subUpwardMask p.1.1.1 p.1.1.2 t t' &&
              (((p.2[(p.2.length / 6).unpair.1]?).getD [])[t']?.getD false)) ||
            (((p.2[(p.2.length / 6).unpair.2]?).getD [])[t']?.getD false) :=
        (primrec_list_all (hr2k.comp Primrec.fst) ht'_pred).to₂
      exact Primrec.list_map hr2k ht_fn
    have hb5 : Primrec fun p : EvalCtx ↦
        (List.range (2 ^ p.1.1.1)).map fun t ↦
          (((p.2[(p.2.length / 6).unpair.1]?).getD [])[t]?.getD false) ||
          (((p.2[(p.2.length / 6).unpair.2]?).getD [])[t]?.getD false) :=
      Primrec.list_map hr2k (Primrec.or.comp
        (Primrec.option_getD.comp (Primrec.list_getElem?.comp (he1.comp Primrec.fst) Primrec.snd)
          (Primrec.const false))
        (Primrec.option_getD.comp (Primrec.list_getElem?.comp (he2.comp Primrec.fst) Primrec.snd)
          (Primrec.const false))).to₂
    exact (Primrec.option_some.comp
      (Primrec.cond (Primrec.beq.comp hc (Primrec.const 0)) hb0
      (Primrec.cond (Primrec.beq.comp hr (Primrec.const 0)) hb0
      (Primrec.cond (Primrec.beq.comp hr (Primrec.const 1)) hb1
      (Primrec.cond (Primrec.beq.comp hr (Primrec.const 2)) hb2
      (Primrec.cond (Primrec.beq.comp hr (Primrec.const 3)) hb3
      (Primrec.cond (Primrec.beq.comp hr (Primrec.const 4)) hb4 hb5))))))).to₂
  refine Primrec.nat_strong_rec (fun (cfg : (ℕ × ℕ) × List ℕ) (c : ℕ) ↦
      evalCodeMask cfg.1.1 cfg.1.2 cfg.2 c) hg fun cfg c ↦ ?_
  simp only [g, List.length_map, List.length_range]
  congr 1
  conv_rhs => unfold evalCodeMask
  by_cases hc : c = 0
  · subst hc; rfl
  · simp only [hc, ↓reduceDIte]
    have h0b : (c == 0) = false := beq_eq_false_iff_ne.mpr hc
    have h1 : (c / 6).unpair.1 < c := by have := Nat.unpair_left_le (c / 6); omega
    have h2 : (c / 6).unpair.2 < c := by have := Nat.unpair_right_le (c / 6); omega
    have hmod : c % 6 < 6 := Nat.mod_lt c (by decide)
    rcases (by omega : c % 6 = 0 ∨ c % 6 = 1 ∨ c % 6 = 2 ∨ c % 6 = 3 ∨ c % 6 = 4 ∨ c % 6 = 5)
      with hr | hr | hr | hr | hr | hr <;> simp [h0b, hr, h1, h2]

/-- Carrier wrapper for finite worlds `Fin k` avoiding `PartialOrder (Fin k)` diamond. -/
structure MaskWorld (k : ℕ) where
  /-- Underlying `Fin k` index. -/
  idx : Fin k
  deriving DecidableEq

/-- Subset of `MaskWorld k` decoded from a bitmask `m : ℕ`. -/
def maskToSet (k m : ℕ) : Set (MaskWorld k) := {w : MaskWorld k | m.testBit w.idx.1 = true}

/-- Bitmask encoding a subset `s : Set (MaskWorld k)` via `Finset.equivBitIndices`. -/
noncomputable def setToMask (k : ℕ) (s : Set (MaskWorld k)) : ℕ := by
  classical
  exact Finset.equivBitIndices.symm
    ((Finset.range k).filter fun i ↦ ∃ h : i < k, (⟨⟨i, h⟩⟩ : MaskWorld k) ∈ s)

private lemma setToMask_lt (k : ℕ) (s : Set (MaskWorld k)) : setToMask k s < 2 ^ k := by
  classical
  unfold setToMask
  rw [Finset.equivBitIndices_symm_apply]
  exact Nat.geomSum_lt (by decide) fun i hi ↦ by
    simp only [Finset.mem_filter, Finset.mem_range] at hi
    exact hi.1

private lemma testBit_setToMask (k : ℕ) (s : Set (MaskWorld k)) (w : MaskWorld k) :
    (setToMask k s).testBit w.idx.1 = true ↔ w ∈ s := by
  classical
  unfold setToMask
  simp [w.idx.2]

private lemma maskToSet_setToMask (k : ℕ) (s : Set (MaskWorld k)) :
    maskToSet k (setToMask k s) = s := by
  ext w; exact testBit_setToMask k s w

/-- Build a genuine `KripkeModel.{0, 0} ℕ` on `MaskWorld k` from any valid `(k, rel, vals)`
bitmask. -/
def modelOfMask (k rel : ℕ) (vals : List ℕ)
    (hpo : isPartialOrderMask k rel = true)
    (hpers : isPersistentVal k rel vals = true) : KripkeModel.{0, 0} ℕ :=
  have hpo' : ∀ i : Fin k, rel.testBit (i.1 * k + i.1) = true ∧
      (∀ j : Fin k, (rel.testBit (i.1 * k + j.1) = true →
        rel.testBit (j.1 * k + i.1) = true → i = j) ∧
        ∀ m : Fin k, rel.testBit (i.1 * k + j.1) = true → rel.testBit (j.1 * k + m.1) = true →
          rel.testBit (i.1 * k + m.1) = true) := by
    intro i
    have hi := List.all_eq_true.mp hpo i.1 (List.mem_range.mpr i.2)
    rw [Bool.and_eq_true] at hi
    refine ⟨hi.1, fun j ↦ ?_⟩
    have hj := List.all_eq_true.mp hi.2 j.1 (List.mem_range.mpr j.2)
    rw [Bool.and_eq_true] at hj
    refine ⟨fun h1 h2 ↦ Fin.ext ?_, fun m h1 h2 ↦ ?_⟩
    · simpa [h1, h2] using hj.1
    · have hm := List.all_eq_true.mp hj.2 m.1 (List.mem_range.mpr m.2)
      simpa [h1, h2] using hm
  let po : PartialOrder (MaskWorld k) := {
    le := fun a b ↦ rel.testBit (a.idx.1 * k + b.idx.1) = true
    le_refl := fun a ↦ (hpo' a.idx).1
    le_trans := fun a b c h1 h2 ↦ ((hpo' a.idx).2 b.idx).2 c.idx h1 h2
    le_antisymm := fun a b h1 h2 ↦ by
      cases a; cases b
      exact congrArg MaskWorld.mk (((hpo' _).2 _).1 h1 h2)
  }
  { World := MaskWorld k
    instPartialOrder := po
    val := fun p ↦ @UpperSet.mk (MaskWorld k) po.toLE
      {w : MaskWorld k | ((vals[p]?).getD 0).testBit w.idx.1 = true} (by
        intro a b hab ha
        change ((vals[p]?).getD 0).testBit a.idx.1 = true at ha
        change ((vals[p]?).getD 0).testBit b.idx.1 = true
        rcases hv : vals[p]? with _ | vm
        · rw [hv, Option.getD_none, Nat.zero_testBit] at ha
          exact absurd ha Bool.false_ne_true
        · rw [hv, Option.getD_some] at ha
          rw [Option.getD_some]
          have hmem : vm ∈ vals := List.mem_of_getElem? hv
          have hp1 := List.all_eq_true.mp hpers vm hmem
          have hp2 := List.all_eq_true.mp hp1 a.idx.1 (List.mem_range.mpr a.idx.2)
          have hp3 := List.all_eq_true.mp hp2 b.idx.1 (List.mem_range.mpr b.idx.2)
          have hab' : rel.testBit (a.idx.1 * k + b.idx.1) = true := hab
          simpa [hab', ha] using hp3) }

/-- Exact soundness/completeness of `evalCodeMask`: for every formula `φ` and mask `t < 2 ^ k`,
`(evalCodeMask k rel vals φ.encodeFormula)[t]?.getD false = true` iff
`Supports (modelOfMask ...) (maskToSet k t) φ`. -/
theorem evalCodeMask_iff_supports (k rel : ℕ) (vals : List ℕ)
    (hpo : isPartialOrderMask k rel = true) (hpers : isPersistentVal k rel vals = true)
    (φ : Formula ℕ) :
    ∀ t < 2 ^ k,
      ((evalCodeMask k rel vals φ.encodeFormula)[t]?.getD false = true) ↔
        Supports (modelOfMask k rel vals hpo hpers) (maskToSet k t) φ := by
  induction φ with
  | bot =>
    intro t ht
    rw [Formula.encodeFormula_bot]
    conv_lhs => unfold evalCodeMask
    simp only [↓reduceDIte, List.getElem?_map, List.getElem?_range ht, Option.map_some,
      Option.getD_some, isEmptyMask, List.all_eq_true, List.mem_range, Bool.not_eq_true']
    change (∀ i < k, t.testBit i = false) ↔ maskToSet k t = ∅
    rw [Set.eq_empty_iff_forall_notMem]
    constructor
    · intro h w hw
      exact Bool.false_ne_true ((h w.idx.1 w.idx.2).symm.trans hw)
    · intro h i hi
      exact Bool.eq_false_iff.mpr (h ⟨⟨i, hi⟩⟩)
  | var p =>
    intro t ht
    rw [Formula.encodeFormula_var]
    conv_lhs => unfold evalCodeMask
    have h0 : 6 * p + 1 ≠ 0 := by omega
    have hmod : (6 * p + 1) % 6 = 1 := by omega
    have hdiv : (6 * p + 1) / 6 = p := by omega
    simp only [h0, ↓reduceDIte, hmod, show (1 == 0) = false from rfl,
      show (1 == 1) = true from rfl, Bool.false_eq_true, ↓reduceIte, hdiv,
      List.getElem?_map, List.getElem?_range ht, Option.map_some, Option.getD_some,
      List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true']
    change (∀ w < k, t.testBit w = false ∨ (vals[p]?.getD 0).testBit w = true) ↔
      ∀ w ∈ maskToSet k t, (vals[p]?.getD 0).testBit w.idx.1 = true
    constructor
    · intro h w hw
      exact (h w.idx.1 w.idx.2).resolve_left (by simp [show t.testBit w.idx.1 = true from hw])
    · intro h i hi
      by_cases hbi : t.testBit i = true
      · exact Or.inr (h ⟨⟨i, hi⟩⟩ hbi)
      · exact Or.inl (Bool.eq_false_iff.mpr hbi)
  | and ψ χ ih₁ ih₂ =>
    intro t ht
    rw [Formula.encodeFormula_and]
    conv_lhs => unfold evalCodeMask
    have h0 : 6 * Nat.pair ψ.encodeFormula χ.encodeFormula + 2 ≠ 0 := by omega
    have hmod : (6 * Nat.pair ψ.encodeFormula χ.encodeFormula + 2) % 6 = 2 := by omega
    have hdiv : (6 * Nat.pair ψ.encodeFormula χ.encodeFormula + 2) / 6 =
        Nat.pair ψ.encodeFormula χ.encodeFormula := by omega
    simp only [h0, ↓reduceDIte, hmod, show (2 == 0) = false from rfl,
      show (2 == 1) = false from rfl, show (2 == 2) = true from rfl,
      Bool.false_eq_true, ↓reduceIte, hdiv, Nat.unpair_pair, List.getElem?_map,
      List.getElem?_range ht, Option.map_some, Option.getD_some, Bool.and_eq_true,
      ih₁ t ht, ih₂ t ht]
    rfl
  | lori ψ χ ih₁ ih₂ =>
    intro t ht
    rw [Formula.encodeFormula_lori]
    conv_lhs => unfold evalCodeMask
    have h0 : 6 * Nat.pair ψ.encodeFormula χ.encodeFormula + 5 ≠ 0 := by omega
    have hmod : (6 * Nat.pair ψ.encodeFormula χ.encodeFormula + 5) % 6 = 5 := by omega
    have hdiv : (6 * Nat.pair ψ.encodeFormula χ.encodeFormula + 5) / 6 =
        Nat.pair ψ.encodeFormula χ.encodeFormula := by omega
    simp only [h0, ↓reduceDIte, hmod, show (5 == 0) = false from rfl,
      show (5 == 1) = false from rfl, show (5 == 2) = false from rfl,
      show (5 == 3) = false from rfl, show (5 == 4) = false from rfl,
      Bool.false_eq_true, ↓reduceIte, hdiv, Nat.unpair_pair, List.getElem?_map,
      List.getElem?_range ht, Option.map_some, Option.getD_some, Bool.or_eq_true,
      ih₁ t ht, ih₂ t ht]
    rfl
  | lor ψ χ ih₁ ih₂ =>
    intro t ht
    rw [Formula.encodeFormula_lor]
    conv_lhs => unfold evalCodeMask
    have h0 : 6 * Nat.pair ψ.encodeFormula χ.encodeFormula + 3 ≠ 0 := by omega
    have hmod : (6 * Nat.pair ψ.encodeFormula χ.encodeFormula + 3) % 6 = 3 := by omega
    have hdiv : (6 * Nat.pair ψ.encodeFormula χ.encodeFormula + 3) / 6 =
        Nat.pair ψ.encodeFormula χ.encodeFormula := by omega
    simp only [h0, ↓reduceDIte, hmod, show (3 == 0) = false from rfl,
      show (3 == 1) = false from rfl, show (3 == 2) = false from rfl,
      show (3 == 3) = true from rfl, Bool.false_eq_true, ↓reduceIte, hdiv, Nat.unpair_pair,
      List.getElem?_map, List.getElem?_range ht, Option.map_some, Option.getD_some,
      List.any_eq_true, List.mem_range, Bool.and_eq_true]
    change (∃ t₁ < 2 ^ k, ∃ t₂ < 2 ^ k,
      (unionEqMask k t t₁ t₂ = true ∧
        (evalCodeMask k rel vals ψ.encodeFormula)[t₁]?.getD false = true) ∧
        (evalCodeMask k rel vals χ.encodeFormula)[t₂]?.getD false = true) ↔
      ∃ s₁ s₂ : Set (MaskWorld k), maskToSet k t = s₁ ∪ s₂ ∧
        Supports (modelOfMask k rel vals hpo hpers) s₁ ψ ∧
        Supports (modelOfMask k rel vals hpo hpers) s₂ χ
    constructor
    · rintro ⟨t₁, ht₁, t₂, ht₂, ⟨hu, h₁⟩, h₂⟩
      refine ⟨maskToSet k t₁, maskToSet k t₂, ?_, (ih₁ t₁ ht₁).mp h₁, (ih₂ t₂ ht₂).mp h₂⟩
      ext w
      have hw := List.all_eq_true.mp hu w.idx.1 (List.mem_range.mpr w.idx.2)
      simp only [beq_iff_eq] at hw
      change t.testBit w.idx.1 = true ↔
        t₁.testBit w.idx.1 = true ∨ t₂.testBit w.idx.1 = true
      rw [hw, Bool.or_eq_true]
    · rintro ⟨s₁, s₂, heq, h₁, h₂⟩
      have h1' : (evalCodeMask k rel vals ψ.encodeFormula)[setToMask k s₁]?.getD false = true := by
        rw [ih₁ _ (setToMask_lt k s₁), maskToSet_setToMask]; exact h₁
      have h2' : (evalCodeMask k rel vals χ.encodeFormula)[setToMask k s₂]?.getD false = true := by
        rw [ih₂ _ (setToMask_lt k s₂), maskToSet_setToMask]; exact h₂
      refine ⟨setToMask k s₁, setToMask_lt k s₁, setToMask k s₂, setToMask_lt k s₂,
        ⟨?_, h1'⟩, h2'⟩
      rw [unionEqMask, List.all_eq_true]
      intro i hi
      rw [List.mem_range] at hi
      simp only [beq_iff_eq]
      have hmem : t.testBit i = true ↔
          ((setToMask k s₁).testBit i = true ∨ (setToMask k s₂).testBit i = true) := by
        rw [testBit_setToMask k s₁ ⟨⟨i, hi⟩⟩, testBit_setToMask k s₂ ⟨⟨i, hi⟩⟩]
        exact Set.ext_iff.mp heq ⟨⟨i, hi⟩⟩
      cases hti : t.testBit i <;> cases h1i : (setToMask k s₁).testBit i <;>
        cases h2i : (setToMask k s₂).testBit i <;> simp_all
  | imp ψ χ ih₁ ih₂ =>
    intro t ht
    rw [Formula.encodeFormula_imp]
    conv_lhs => unfold evalCodeMask
    have h0 : 6 * Nat.pair ψ.encodeFormula χ.encodeFormula + 4 ≠ 0 := by omega
    have hmod : (6 * Nat.pair ψ.encodeFormula χ.encodeFormula + 4) % 6 = 4 := by omega
    have hdiv : (6 * Nat.pair ψ.encodeFormula χ.encodeFormula + 4) / 6 =
        Nat.pair ψ.encodeFormula χ.encodeFormula := by omega
    simp only [h0, ↓reduceDIte, hmod, show (4 == 0) = false from rfl,
      show (4 == 1) = false from rfl, show (4 == 2) = false from rfl,
      show (4 == 3) = false from rfl, show (4 == 4) = true from rfl,
      Bool.false_eq_true, ↓reduceIte, hdiv, Nat.unpair_pair, List.getElem?_map,
      List.getElem?_range ht, Option.map_some, Option.getD_some, List.all_eq_true,
      List.mem_range, Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff]
    change (∀ t' < 2 ^ k,
      (subUpwardMask k rel t t' = false ∨
        (evalCodeMask k rel vals ψ.encodeFormula)[t']?.getD false = false) ∨
        (evalCodeMask k rel vals χ.encodeFormula)[t']?.getD false = true) ↔
      ∀ s : Set (MaskWorld k),
        s ⊆ {v : MaskWorld k | ∃ w ∈ maskToSet k t, rel.testBit (w.idx.1 * k + v.idx.1) = true} →
        Supports (modelOfMask k rel vals hpo hpers) s ψ →
        Supports (modelOfMask k rel vals hpo hpers) s χ
    have hsub_iff : ∀ t' < 2 ^ k, subUpwardMask k rel t t' = true ↔
        maskToSet k t' ⊆
          {v : MaskWorld k | ∃ w ∈ maskToSet k t, rel.testBit (w.idx.1 * k + v.idx.1) = true} := by
      intro t' _
      simp only [subUpwardMask, List.all_eq_true, List.mem_range, Bool.or_eq_true,
        Bool.not_eq_true', List.any_eq_true, Bool.and_eq_true]
      constructor
      · intro h v hv
        rcases h v.idx.1 v.idx.2 with hfv | ⟨w, hw, htw, hrel⟩
        · exact absurd (hfv.symm.trans hv) Bool.false_ne_true
        · exact ⟨⟨⟨w, hw⟩⟩, htw, hrel⟩
      · intro h v hv
        by_cases htv : t'.testBit v = true
        · obtain ⟨w, htw, hrel⟩ := h (show (⟨⟨v, hv⟩⟩ : MaskWorld k) ∈ maskToSet k t' from htv)
          exact Or.inr ⟨w.idx.1, w.idx.2, htw, hrel⟩
        · exact Or.inl (Bool.eq_false_iff.mpr htv)
    constructor
    · intro h s hs hψ
      let t' := setToMask k s
      have ht' : t' < 2 ^ k := setToMask_lt k s
      have hsu : subUpwardMask k rel t t' = true := by
        rw [hsub_iff t' ht', maskToSet_setToMask]; exact hs
      have hψ' : (evalCodeMask k rel vals ψ.encodeFormula)[t']?.getD false = true := by
        rw [ih₁ t' ht', maskToSet_setToMask]; exact hψ
      have hχ' : (evalCodeMask k rel vals χ.encodeFormula)[t']?.getD false = true :=
        (h t' ht').resolve_left (by simp [hsu, hψ'])
      have hχ := (ih₂ t' ht').mp hχ'
      rwa [maskToSet_setToMask] at hχ
    · intro h t' ht'
      by_cases hboth : subUpwardMask k rel t t' = true ∧
          (evalCodeMask k rel vals ψ.encodeFormula)[t']?.getD false = true
      · exact Or.inr ((ih₂ t' ht').mpr (h (maskToSet k t') ((hsub_iff t' ht').mp hboth.1)
          ((ih₁ t' ht').mp hboth.2)))
      · rw [not_and_or] at hboth
        exact Or.inl (hboth.imp Bool.eq_false_iff.mpr Bool.eq_false_iff.mpr)

private def refutChecks (φ : Formula ℕ) (n : ℕ) : Bool :=
  let k := n.unpair.1.unpair.1
  let rel := n.unpair.1.unpair.2
  let t := n.unpair.2.unpair.1
  let vals := Denumerable.ofNat (List ℕ) n.unpair.2.unpair.2
  isPartialOrderMask k rel &&
  isPersistentVal k rel vals &&
  decide (t < 2 ^ k) &&
  !((evalCodeMask k rel vals φ.encodeFormula)[t]?.getD false)

private theorem primrec_refutChecks :
    Primrec fun p : Formula ℕ × ℕ ↦ refutChecks p.1 p.2 := by
  have hk : Primrec fun p : Formula ℕ × ℕ ↦ p.2.unpair.1.unpair.1 :=
    Primrec.fst.comp (Primrec.unpair.comp (Primrec.fst.comp (Primrec.unpair.comp Primrec.snd)))
  have hrel : Primrec fun p : Formula ℕ × ℕ ↦ p.2.unpair.1.unpair.2 :=
    Primrec.snd.comp (Primrec.unpair.comp (Primrec.fst.comp (Primrec.unpair.comp Primrec.snd)))
  have ht : Primrec fun p : Formula ℕ × ℕ ↦ p.2.unpair.2.unpair.1 :=
    Primrec.fst.comp (Primrec.unpair.comp (Primrec.snd.comp (Primrec.unpair.comp Primrec.snd)))
  have hvcode : Primrec fun p : Formula ℕ × ℕ ↦ p.2.unpair.2.unpair.2 :=
    Primrec.snd.comp (Primrec.unpair.comp (Primrec.snd.comp (Primrec.unpair.comp Primrec.snd)))
  have hvals : Primrec fun p : Formula ℕ × ℕ ↦
      Denumerable.ofNat (List ℕ) p.2.unpair.2.unpair.2 :=
    (Primrec.ofNat (List ℕ)).comp hvcode
  have hcfg : Primrec fun p : Formula ℕ × ℕ ↦
      ((p.2.unpair.1.unpair.1, p.2.unpair.1.unpair.2),
        Denumerable.ofNat (List ℕ) p.2.unpair.2.unpair.2) :=
    Primrec.pair (Primrec.pair hk hrel) hvals
  have hpo := primrec_isPartialOrderMask.comp hk hrel
  have hpers := primrec_isPersistentVal.comp hcfg
  have hlt : Primrec fun p : Formula ℕ × ℕ ↦
      decide (p.2.unpair.2.unpair.1 < 2 ^ p.2.unpair.1.unpair.1) :=
    (Primrec.nat_lt.comp ht (Primrec.nat_pow.comp (Primrec.const 2) hk)).decide
  have henc : Primrec fun p : Formula ℕ × ℕ ↦ p.1.encodeFormula :=
    Primrec.encode.comp Primrec.fst
  have hev := Primrec.not.comp (Primrec.option_getD.comp
    (Primrec.list_getElem?.comp (primrec_evalCodeMask.comp hcfg henc) ht)
    (Primrec.const false))
  exact Primrec.and.comp (Primrec.and.comp (Primrec.and.comp hpo hpers) hlt) hev

/-- Refutability `fun φ : Formula ℕ ↦ ¬ Valid.{0, 0} φ` is recursively enumerable (`REPred`). -/
theorem rePred_not_valid : REPred (fun φ : Formula ℕ ↦ ¬ Valid.{0, 0} φ) := by
  have hcomp : ComputablePred fun p : Formula ℕ × ℕ ↦ refutChecks p.1 p.2 = true :=
    ⟨inferInstance, primrec_refutChecks.to_comp.of_eq fun p ↦ (Bool.decide_coe _).symm⟩
  refine (ComputablePred.rePred_exists (p := fun φ n ↦ refutChecks φ n = true) hcomp).of_eq
    fun φ ↦ ?_
  classical
  constructor
  · rintro ⟨n, hchk⟩
    simp only [refutChecks, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hchk
    rcases hchk with ⟨⟨⟨hpo, hpers⟩, ht⟩, hfalse⟩
    intro hval
    have hsup := valid_iff.mp hval
      (modelOfMask n.unpair.1.unpair.1 n.unpair.1.unpair.2
        (Denumerable.ofNat (List ℕ) n.unpair.2.unpair.2) hpo hpers)
      (maskToSet n.unpair.1.unpair.1 n.unpair.2.unpair.1)
    have htrue :=
      (evalCodeMask_iff_supports _ _ _ hpo hpers φ n.unpair.2.unpair.1 ht).mpr hsup
    exact Bool.false_ne_true (hfalse.symm.trans htrue)
  · intro hnot
    rcases finite_model_property hnot with ⟨M, t, hfin, _, hnt⟩
    have : Fintype M.World := Fintype.ofFinite M.World
    let k := Fintype.card M.World
    let eFin : Fin k ≃ M.World := (Fintype.equivFin M.World).symm
    let relSet : Set (MaskWorld (k * k)) :=
      {u | eFin ⟨u.idx.1 / k, Nat.div_lt_of_lt_mul u.idx.2⟩ ≤
           eFin ⟨u.idx.1 % k, Nat.mod_lt _ (Nat.pos_of_ne_zero
             fun h0 ↦ Nat.not_lt_zero u.idx.1 (by simpa [h0] using u.idx.2))⟩}
    let rel := setToMask (k * k) relSet
    have hbit_rel : ∀ a b : MaskWorld k, rel.testBit (a.idx.1 * k + b.idx.1) = true ↔
        eFin a.idx ≤ eFin b.idx := by
      intro a b
      have hij : a.idx.1 * k + b.idx.1 < k * k := by
        have h1 : a.idx.1 + 1 ≤ k := a.idx.2
        have h2 : (a.idx.1 + 1) * k ≤ k * k := Nat.mul_le_mul_right k h1
        have h3 : (a.idx.1 + 1) * k = a.idx.1 * k + k := Nat.succ_mul a.idx.1 k
        have hb : b.idx.1 < k := b.idx.2
        omega
      rw [testBit_setToMask (k * k) relSet ⟨⟨a.idx.1 * k + b.idx.1, hij⟩⟩]
      have hkpos : 0 < k := Nat.pos_of_ne_zero fun h0 ↦ by have := a.idx.2; omega
      have hdiv : (a.idx.1 * k + b.idx.1) / k = a.idx.1 := by
        rw [Nat.mul_comm a.idx.1 k, Nat.mul_add_div hkpos, Nat.div_eq_of_lt b.idx.2, Nat.add_zero]
      have hmod : (a.idx.1 * k + b.idx.1) % k = b.idx.1 := by
        rw [Nat.mul_comm a.idx.1 k, Nat.mul_add_mod, Nat.mod_eq_of_lt b.idx.2]
      simp only [relSet, Set.mem_ofPred_eq, hdiv, hmod, Fin.eta]
    let bound : ℕ := φ.encodeFormula + 1
    let vals : List ℕ := (List.range bound).map fun p ↦
      setToMask k {w : MaskWorld k | eFin w.idx ∈ M.val p}
    have hpo : isPartialOrderMask k rel = true := by
      rw [isPartialOrderMask, List.all_eq_true]
      intro i hi; rw [List.mem_range] at hi
      rw [Bool.and_eq_true]
      refine ⟨(hbit_rel ⟨⟨i, hi⟩⟩ ⟨⟨i, hi⟩⟩).mpr le_rfl, List.all_eq_true.mpr fun j hj ↦ ?_⟩
      rw [List.mem_range] at hj
      rw [Bool.and_eq_true]
      refine ⟨?_, List.all_eq_true.mpr fun m hm ↦ ?_⟩
      · by_cases h1 : rel.testBit (i * k + j) = true ∧ rel.testBit (j * k + i) = true
        · have heq := le_antisymm ((hbit_rel ⟨⟨i, hi⟩⟩ ⟨⟨j, hj⟩⟩).mp h1.1)
            ((hbit_rel ⟨⟨j, hj⟩⟩ ⟨⟨i, hi⟩⟩).mp h1.2)
          have hij : i = j := congrArg Fin.val (eFin.injective heq)
          simp [hij]
        · rw [not_and_or] at h1
          rcases h1 with h1 | h1 <;> simp [Bool.eq_false_iff.mpr h1]
      · rw [List.mem_range] at hm
        by_cases h1 : rel.testBit (i * k + j) = true ∧ rel.testBit (j * k + m) = true
        · have htr := ((hbit_rel ⟨⟨i, hi⟩⟩ ⟨⟨j, hj⟩⟩).mp h1.1).trans
            ((hbit_rel ⟨⟨j, hj⟩⟩ ⟨⟨m, hm⟩⟩).mp h1.2)
          simp [(hbit_rel ⟨⟨i, hi⟩⟩ ⟨⟨m, hm⟩⟩).mpr htr]
        · rw [not_and_or] at h1
          rcases h1 with h1 | h1 <;> simp [Bool.eq_false_iff.mpr h1]
    have hpers : isPersistentVal k rel vals = true := by
      rw [isPersistentVal, List.all_eq_true]
      intro vm hvm
      rcases List.mem_map.mp hvm with ⟨p, _, rfl⟩
      rw [List.all_eq_true]; intro i hi; rw [List.mem_range] at hi
      rw [List.all_eq_true]; intro j hj; rw [List.mem_range] at hj
      by_cases h1 : rel.testBit (i * k + j) = true ∧
          (setToMask k {u : MaskWorld k | eFin u.idx ∈ M.val p}).testBit i = true
      · have hle := (hbit_rel ⟨⟨i, hi⟩⟩ ⟨⟨j, hj⟩⟩).mp h1.1
        have hpi : eFin ⟨i, hi⟩ ∈ M.val p := (testBit_setToMask k _ ⟨⟨i, hi⟩⟩).mp h1.2
        have hpj : eFin ⟨j, hj⟩ ∈ M.val p := (M.val p).upper hle hpi
        have hbit_j :
            (setToMask k {w : MaskWorld k | eFin w.idx ∈ M.val p}).testBit j = true :=
          (testBit_setToMask k {w : MaskWorld k | eFin w.idx ∈ M.val p} ⟨⟨j, hj⟩⟩).mpr hpj
        simp [hbit_j]
      · rw [not_and_or] at h1
        rcases h1 with h1 | h1 <;> simp [Bool.eq_false_iff.mpr h1]
    let M' := modelOfMask k rel vals hpo hpers
    let e : M'.World ≃ M.World := {
      toFun := fun w ↦ eFin w.idx
      invFun := fun x ↦ ⟨eFin.symm x⟩
      left_inv := fun w ↦ by cases w; exact congrArg MaskWorld.mk (eFin.symm_apply_apply _)
      right_inv := fun x ↦ eFin.apply_symm_apply x
    }
    have hagree : ∀ (ψ : Formula ℕ), (∀ p ∈ ψ.varSet, p < bound) →
        ∀ (s : Team M'), Supports M' s ψ ↔ Supports M (e '' s) ψ := by
      intro ψ
      have he_iso : ∀ a b : M'.World, a ≤ b ↔ e a ≤ e b := hbit_rel
      have hup_eq : ∀ s : Team M',
          upwardClosure M (e '' s) = e '' upwardClosure M' s := by
        intro s; ext y
        constructor
        · rintro ⟨_, ⟨a, ha, rfl⟩, hle⟩
          exact ⟨e.symm y, ⟨a, ha, (he_iso a (e.symm y)).mpr (by simpa using hle)⟩,
            e.apply_symm_apply y⟩
        · rintro ⟨b, ⟨a, ha, hab⟩, rfl⟩
          exact ⟨e a, ⟨a, ha, rfl⟩, (he_iso a b).mp hab⟩
      induction ψ with
      | var p =>
        intro hp s
        have hpb : p < bound := hp p (Set.mem_singleton p)
        have hmem_val : ∀ a : M'.World, a ∈ M'.val p ↔ e a ∈ M.val p := by
          intro a
          change ((vals[p]?).getD 0).testBit a.idx.1 = true ↔ e a ∈ M.val p
          simp only [vals, List.getElem?_map, List.getElem?_range hpb, Option.map_some,
            Option.getD_some]
          exact testBit_setToMask k _ a
        rw [supports_var, supports_var]
        constructor
        · rintro h _ ⟨a, ha, rfl⟩
          exact (hmem_val a).mp (h a ha)
        · intro h a ha
          exact (hmem_val a).mpr (h (e a) ⟨a, ha, rfl⟩)
      | bot =>
        intro _ s
        rw [supports_bot, supports_bot, Set.image_eq_empty]
      | and a b iha ihb =>
        intro hp s
        exact and_congr (iha (fun p h ↦ hp p (Or.inl h)) s) (ihb (fun p h ↦ hp p (Or.inr h)) s)
      | lori a b iha ihb =>
        intro hp s
        exact or_congr (iha (fun p h ↦ hp p (Or.inl h)) s) (ihb (fun p h ↦ hp p (Or.inr h)) s)
      | lor a b iha ihb =>
        intro hp s
        constructor
        · rintro ⟨s₁, s₂, rfl, h₁, h₂⟩
          exact ⟨e '' s₁, e '' s₂, Set.image_union e s₁ s₂,
            (iha (fun p h ↦ hp p (Or.inl h)) s₁).mp h₁,
            (ihb (fun p h ↦ hp p (Or.inr h)) s₂).mp h₂⟩
        · rintro ⟨r₁, r₂, heq, h₁, h₂⟩
          have hr₁ : e '' (e.symm '' r₁) = r₁ := by ext y; simp
          have hr₂ : e '' (e.symm '' r₂) = r₂ := by ext y; simp
          refine ⟨e.symm '' r₁, e.symm '' r₂, ?_,
            (iha (fun p h ↦ hp p (Or.inl h)) _).mpr (hr₁.symm ▸ h₁),
            (ihb (fun p h ↦ hp p (Or.inr h)) _).mpr (hr₂.symm ▸ h₂)⟩
          ext a
          constructor
          · intro ha
            have hmem : e a ∈ r₁ ∪ r₂ := heq ▸ ⟨a, ha, rfl⟩
            exact hmem.elim (fun h ↦ Or.inl ⟨e a, h, e.symm_apply_apply a⟩)
              (fun h ↦ Or.inr ⟨e a, h, e.symm_apply_apply a⟩)
          · rintro (⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩)
            · rcases (heq.symm ▸ Or.inl hy : y ∈ e '' s) with ⟨x, hx, rfl⟩
              simpa using hx
            · rcases (heq.symm ▸ Or.inr hy : y ∈ e '' s) with ⟨x, hx, rfl⟩
              simpa using hx
      | imp a b iha ihb =>
        intro hp s
        simp only [supports_imp, hup_eq]
        constructor
        · intro h r hr ha
          have hsub : e.symm '' r ⊆ upwardClosure M' s := by
            rintro _ ⟨y, hy, rfl⟩
            rcases hr hy with ⟨v, hv, rfl⟩
            simpa using hv
          have hreq : e '' (e.symm '' r) = r := by ext y; simp
          exact hreq ▸ (ihb (fun p h ↦ hp p (Or.inr h)) _).mp
            (h _ hsub ((iha (fun p h ↦ hp p (Or.inl h)) _).mpr (hreq.symm ▸ ha)))
        · intro h s' hs' ha
          exact (ihb (fun p h ↦ hp p (Or.inr h)) s').mpr
            (h (e '' s') (Set.image_mono hs')
              ((iha (fun p h ↦ hp p (Or.inl h)) s').mp ha))
    let tMask := setToMask k (e.symm '' t)
    have htMask_lt : tMask < 2 ^ k := setToMask_lt k _
    have hnt' : ¬ Supports M' (maskToSet k tMask) φ := by
      have hag := hagree φ φ.var_lt_encodeFormula_succ (maskToSet k tMask)
      rw [hag]
      have himg : e '' (maskToSet k tMask : Team M') = t := by
        have hm : (maskToSet k tMask : Team M') = e.symm '' t := maskToSet_setToMask k _
        rw [hm]
        ext y; simp
      rwa [himg]
    have hfalse : (evalCodeMask k rel vals φ.encodeFormula)[tMask]?.getD false = false :=
      Bool.eq_false_iff.mpr fun ht' ↦
        hnt' ((evalCodeMask_iff_supports k rel vals hpo hpers φ tMask htMask_lt).mp ht')
    refine ⟨Nat.pair (Nat.pair k rel) (Nat.pair tMask (Encodable.encode vals)), ?_⟩
    simp [refutChecks, Nat.unpair_pair, hpo, hpers, htMask_lt, hfalse]

/-! ### Part 2: c.e. (Validity via Hilbert Proof Enumeration of Resolutions) -/

private def validChecks (φ : Formula ℕ) (n : ℕ) : Bool :=
  (resCodes φ.encodeFormula).any fun c ↦ isHilbertProof c (Denumerable.ofNat (List ℕ) n)

private theorem primrec_validChecks :
    Primrec fun p : Formula ℕ × ℕ ↦ validChecks p.1 p.2 := by
  have henc : Primrec fun p : Formula ℕ × ℕ ↦ p.1.encodeFormula :=
    Primrec.encode.comp Primrec.fst
  have hpf : Primrec fun p : Formula ℕ × ℕ ↦ Denumerable.ofNat (List ℕ) p.2 :=
    (Primrec.ofNat (List ℕ)).comp Primrec.snd
  exact primrec_list_any (primrec_resCodes.comp henc)
    (primrec_isHilbertProof.comp Primrec.snd (hpf.comp Primrec.fst)).to₂

/-- Validity `Valid.{0, 0} : Formula ℕ → Prop` is recursively enumerable (`REPred`). -/
theorem rePred_valid : REPred (Valid.{0, 0} : Formula ℕ → Prop) := by
  have hcomp : ComputablePred fun p : Formula ℕ × ℕ ↦ validChecks p.1 p.2 = true :=
    ⟨inferInstance, primrec_validChecks.to_comp.of_eq fun p ↦ (Bool.decide_coe _).symm⟩
  refine (ComputablePred.rePred_exists (p := fun φ n ↦ validChecks φ n = true) hcomp).of_eq
    fun φ ↦ ?_
  classical
  rw [valid_iff_exists_mem_resolutions]
  constructor
  · rintro ⟨n, hchk⟩
    simp only [validChecks, resCodes_encodeFormula, List.any_eq_true, List.mem_map] at hchk
    rcases hchk with ⟨_, ⟨α, hα, rfl⟩, hpf⟩
    have hstd : α.IsStandard := Formula.isStandard_of_mem_resolutions hα
    rw [← Formula.ofIntFormula_toIntFormula hstd] at hpf
    have hipc : IntProvable (∅ : Set (IntFormula ℕ)) α.toIntFormula := isHilbertProof_sound hpf
    have hent := (entails_ofIntFormula_iff_ipl ∅ α.toIntFormula).mpr hipc
    rw [Set.image_empty, Formula.ofIntFormula_toIntFormula hstd] at hent
    exact ⟨α, hα, hent⟩
  · rintro ⟨α, hα, hval⟩
    have hstd : α.IsStandard := Formula.isStandard_of_mem_resolutions hα
    have hent : Entails.{0, 0} (Formula.ofIntFormula '' (∅ : Set (IntFormula ℕ)))
        (Formula.ofIntFormula α.toIntFormula) := by
      rw [Set.image_empty, Formula.ofIntFormula_toIntFormula hstd]; exact hval
    have hipc : IntProvable (∅ : Set (IntFormula ℕ)) α.toIntFormula :=
      (entails_ofIntFormula_iff_ipl ∅ α.toIntFormula).mp hent
    obtain ⟨pf, hpf⟩ := isHilbertProof_complete hipc
    rw [Formula.ofIntFormula_toIntFormula hstd] at hpf
    refine ⟨Encodable.encode pf, ?_⟩
    simp only [validChecks, Denumerable.ofNat_encode, resCodes_encodeFormula, List.any_eq_true,
      List.mem_map]
    exact ⟨α.encodeFormula, ⟨α, hα, rfl⟩, hpf⟩

/-! ### Part 3: Decidability Corollary (Section 4.2, line 1779) -/

/-- $\mathsf{InqI}$ is decidable
(`ComputablePred Valid.{0, 0}` on `Formula ℕ`). -/
theorem computablePred_valid : ComputablePred (Valid.{0, 0} : Formula ℕ → Prop) :=
  ComputablePred.computable_iff_re_compl_re'.mpr ⟨rePred_valid, rePred_not_valid⟩

/-- Explicit computable decision procedure for $\mathsf{InqI}$-validity on `Formula ℕ`:
there exists a computable function `f : Formula ℕ → Bool` such that `f φ = true ↔ Valid φ`. -/
theorem exists_computable_decider_valid :
    ∃ f : Formula ℕ → Bool, Computable f ∧ ∀ φ : Formula ℕ, f φ = true ↔ Valid.{0, 0} φ := by
  obtain ⟨f, hf, hfeq⟩ := ComputablePred.computable_iff.mp computablePred_valid
  refine ⟨f, hf, fun φ ↦ ?_⟩
  have := congrFun hfeq φ
  simp only [eq_iff_iff] at this
  exact this.symm

end Decidability
end Papers.arxiv_1704_01866
