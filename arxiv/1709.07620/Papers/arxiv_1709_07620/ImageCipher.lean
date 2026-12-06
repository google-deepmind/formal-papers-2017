module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Musheer Ahmad, Akshay Chopra, "Chaotic
   Dynamic S Boxes Based Substitution Approach for Digital Images", arXiv:1709.07620v1,
   https://arxiv.org/abs/1709.07620. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Cslib.Crypto.Protocols.PerfectSecrecy.Encryption
public import Mathlib.Data.Matrix.Basic
public import Papers.arxiv_1709_07620.ChaoticMaps
public import Papers.arxiv_1709_07620.GaloisAPA
public import Papers.arxiv_1709_07620.LatinFisherYates
import Mathlib.Data.List.OfFn
import Mathlib.Tactic.NormNum

/-!
# Chaotic Dynamic S-Box Image Encryption & Decryption for `arXiv:1709.07620v1`

Formalization of Section 4.2 (Steps A.1–A.13 and the reverse-order decryption algorithm) of
Musheer Ahmad and Akshay Chopra, *Chaotic Dynamic S Boxes Based Substitution Approach for Digital
Images* (`arXiv:1709.07620v1`):

- **2D image carrier & reshaping (Steps A.5, A.12)**: `Image M N := Matrix (Fin M) (Fin N)
  (BitVec 8)` with row-major 1D flattening `flattenImage` / `unflattenImage`.
- **2D geometric transformations (Step A.12 & line 247)**: two `90°` anti-clockwise rotations
  followed by a flip about the left diagonal (`geomEncrypt`), and its exact inverse (`geomDecrypt`:
  flip about the left diagonal followed by two `90°` clockwise rotations).
- **Chaotic index selection (Step A.7)**: extracting 15 fractional decimal digits `d₁…d₁₅` of
  the logistic state `x`, grouping into 5-digit blocks `a₁, a₂, a₃`, and computing
  `(k, l, m) ∈ Fin 1000 × Fin 16 × Fin 16`.
- **CBC-mode chaotic substitution (Steps A.8–A.11)**: `C(i) = C(i - 1) ⊕ P(i) ⊕ Φ ⊕ L(q)` with
  `q = i mod 65536` and ciphertext-dependent logistic stepping `t = (C(i) mod 4) + 1`, together
  with synchronized decryption recovering `P(i) = C(i - 1) ⊕ C(i) ⊕ Φ ⊕ L(q)`.
- **256-bit external key schedule & full `β`-round cipher (Steps A.1–A.6, A.13)**: explicit
  external-key state `ExternalKeyState` (`(x(0), C(0), K)` with `K : BitVec 256`), Step A.4
  round-key update (`defaultStepA4Update`), Step A.6 256-bit Latin square generation
  (`keyedLatinSquare256`), exact left and right invertibility for square `N × N` and rectangular
  `M × N` images, single-pixel sensitivity, `Cslib.Crypto.Protocols.PerfectSecrecy.EncScheme`,
  and a non-degenerate witness instantiated at the exact Section 5 simulation parameters
  (`x(0) = 0.23456`, `λ = 3.99`, `K = 0x12A34F...FD14`, `β = 4`, `256 × 256` images).

## Main definitions

- `Papers.arxiv_1709_07620.Image`: 8-bit grayscale `M × N` digital image.
- `Papers.arxiv_1709_07620.geomEncrypt`, `geomDecrypt`: Step A.12 geometric transform and inverse.
- `Papers.arxiv_1709_07620.selectSBoxIndices`: Step A.7 chaotic digit extraction.
- `Papers.arxiv_1709_07620.encryptPixelList`, `decryptPixelList`: Steps A.7–A.11 pixel loop.
- `Papers.arxiv_1709_07620.ExternalKeyState`, `ExternalCipherConfig`, `defaultStepA4Update`:
  Steps A.2, A.4, A.6 256-bit external key configuration and round-key schedule.
- `Papers.arxiv_1709_07620.RoundKey`, `CipherKey`, `encryptImage`, `decryptImage`: full cipher.
- `Papers.arxiv_1709_07620.imageEncScheme`: `Cslib` private-key encryption scheme instance.

## Main results

- `Papers.arxiv_1709_07620.geomDecrypt_geomEncrypt`, `geomEncrypt_geomDecrypt`: geometric
  invertibility for all dimensions `M × N`.
- `Papers.arxiv_1709_07620.decryptPixelList_encryptPixelList`,
  `encryptPixelList_decryptPixelList`: exact pixel-level CBC chaotic invertibility.
- `Papers.arxiv_1709_07620.decryptImage_encryptImage`, `encryptImage_decryptImage`: exact
  `β`-round image recovery (`paper.md`, Section 4.2, line 247).
- `Papers.arxiv_1709_07620.encryptPixelList_ne_at_first_diff`: single-pixel plaintext
  sensitivity.
- `Papers.arxiv_1709_07620.section5Key_nondegenerate`, `section5Config_nondegenerate`: concrete
  Section 5 parameter and round-keyed Latin square witnesses.
-/

public section

namespace Papers.arxiv_1709_07620

/-- An `M × N` 8-bit grayscale digital image (`paper.md`, Section 4.2, Step A.2). -/
abbrev Image (M N : ℕ) : Type :=
  Matrix (Fin M) (Fin N) (BitVec 8)

/-! ### 1D Reshaping and 2D Geometric Transformations (Steps A.5, A.12 & Decryption) -/

/-- Reshape an `M × N` 2D image into a 1D pixel array of length `M * N` (`paper.md`, Step A.5). -/
def flattenImage {M N : ℕ} (img : Image M N) : Fin (M * N) → BitVec 8 :=
  fun idx ↦
    let rc := finProdFinEquiv.symm idx
    img rc.1 rc.2

/-- Reshape a 1D pixel array of length `M * N` back into an `M × N` 2D image
(`paper.md`, Step A.12). -/
def unflattenImage {M N : ℕ} (arr : Fin (M * N) → BitVec 8) : Image M N :=
  Matrix.of fun r c ↦ arr (finProdFinEquiv (r, c))

/-- `unflattenImage` is a left inverse of `flattenImage`. -/
@[simp]
theorem unflattenImage_flattenImage {M N : ℕ} (img : Image M N) :
    unflattenImage (flattenImage img) = img := by
  ext r c
  simp [unflattenImage, flattenImage]

/-- `unflattenImage` is a right inverse of `flattenImage`. -/
@[simp]
theorem flattenImage_unflattenImage {M N : ℕ} (arr : Fin (M * N) → BitVec 8) :
    flattenImage (unflattenImage arr) = arr := by
  funext idx
  simp only [flattenImage, unflattenImage, Matrix.of_apply, Prod.mk.eta, Equiv.apply_symm_apply]

/-- Rotate an `M × N` image `90°` anti-clockwise, yielding an `N × M` image. -/
def rot90CCW {M N : ℕ} (img : Image M N) : Image N M :=
  Matrix.of fun r c ↦ img c (Fin.rev r)

/-- Rotate an `N × M` image `90°` clockwise, yielding an `M × N` image. -/
def rot90CW {M N : ℕ} (img : Image N M) : Image M N :=
  Matrix.of fun r c ↦ img (Fin.rev c) r

/-- Flip an `M × N` image about its left (main) diagonal (matrix transpose, `M × N → N × M`). -/
def flipLeftDiag {M N : ℕ} (img : Image M N) : Image N M :=
  img.transpose

/-- Rotating `90°` clockwise inverts a `90°` anti-clockwise rotation. -/
@[simp]
theorem rot90CW_rot90CCW {M N : ℕ} (img : Image M N) :
    rot90CW (rot90CCW img) = img := by
  ext r c
  simp [rot90CW, rot90CCW]

/-- Rotating `90°` anti-clockwise inverts a `90°` clockwise rotation. -/
@[simp]
theorem rot90CCW_rot90CW {M N : ℕ} (img : Image N M) :
    rot90CCW (rot90CW img) = img := by
  ext r c
  simp [rot90CW, rot90CCW]

/-- Flipping about the left diagonal is an involution. -/
@[simp]
theorem flipLeftDiag_flipLeftDiag {M N : ℕ} (img : Image M N) :
    flipLeftDiag (flipLeftDiag img) = img := by
  ext r c
  rfl

/-- Step A.12 geometric transformation: two `90°` anti-clockwise rotations followed by a flip about
the left diagonal (`paper.md`, Section 4.2, Step A.12). -/
def geomEncrypt {M N : ℕ} (img : Image M N) : Image N M :=
  flipLeftDiag (rot90CCW (rot90CCW img))

/-- Decryption geometric transformation: flip about the left diagonal followed by two `90°`
clockwise rotations (`paper.md`, Section 4.2, line 247). -/
def geomDecrypt {M N : ℕ} (img : Image N M) : Image M N :=
  rot90CW (rot90CW (flipLeftDiag img))

/-- Closed-form coordinate action of `geomEncrypt`: `(r, c) ↦ img (rev c) (rev r)`. -/
theorem geomEncrypt_apply {M N : ℕ} (img : Image M N) (r : Fin N) (c : Fin M) :
    geomEncrypt img r c = img (Fin.rev c) (Fin.rev r) := by
  rfl

/-- `geomDecrypt` is a left inverse of `geomEncrypt` for arbitrary dimensions `M × N`. -/
@[simp]
theorem geomDecrypt_geomEncrypt {M N : ℕ} (img : Image M N) :
    geomDecrypt (geomEncrypt img) = img := by
  simp [geomDecrypt, geomEncrypt]

/-- `geomDecrypt` is a right inverse of `geomEncrypt` for arbitrary dimensions `M × N`. -/
@[simp]
theorem geomEncrypt_geomDecrypt {M N : ℕ} (img : Image N M) :
    geomEncrypt (geomDecrypt img) = img := by
  simp [geomDecrypt, geomEncrypt]

/-- Bundled equivalence `Image M N ≃ Image N M` for the Step A.12 geometric transformation. -/
def geomEncryptEquiv (M N : ℕ) : Image M N ≃ Image N M where
  toFun := geomEncrypt (M := M) (N := N)
  invFun := geomDecrypt (M := M) (N := N)
  left_inv := geomDecrypt_geomEncrypt (M := M) (N := N)
  right_inv := geomEncrypt_geomDecrypt (M := M) (N := N)

/-! ### Step A.7: Decimal Digit Extraction and S-Box Index Selection -/

/-- Extract the `r`-th fractional decimal digit `d_r ∈ {0, …, 9}` of a real number `x`
(`paper.md`, Section 4.2, Step A.7). -/
noncomputable def decimalDigit (x : ℝ) (r : ℕ) : ℕ :=
  Nat.floor (x * (10 : ℝ) ^ r) % 10

/-- Combine five decimal digits `d_{off+1}…d_{off+5}` into a 5-digit integer
(`paper.md`, Section 4.2, Step A.7, `a₁, a₂, a₃`). -/
noncomputable def fiveDigitBlock (x : ℝ) (off : ℕ) : ℕ :=
  decimalDigit x (off + 1) * 10000 +
  decimalDigit x (off + 2) * 1000 +
  decimalDigit x (off + 3) * 100 +
  decimalDigit x (off + 4) * 10 +
  decimalDigit x (off + 5)

/-- Step A.7 index selection `(k, l, m) ∈ Fin 1000 × Fin 16 × Fin 16` computed from `a₁, a₂, a₃`
via `k = a₁ mod 1000`, `l = a₂ mod 16`, `m = a₃ mod 16` (`paper.md`, lines 220–231). -/
noncomputable def selectSBoxIndices (x : ℝ) : Fin 1000 × Fin 16 × Fin 16 :=
  let a1 := fiveDigitBlock x 0
  let a2 := fiveDigitBlock x 5
  let a3 := fiveDigitBlock x 10
  (⟨a1 % 1000, Nat.mod_lt _ (by decide)⟩,
   ⟨a2 % 16, Nat.mod_lt _ (by decide)⟩,
   ⟨a3 % 16, Nat.mod_lt _ (by decide)⟩)

/-! ### Steps A.7–A.11: CBC Chaotic Pixel Substitution Loop -/

/-- Pixel-by-pixel encryption loop (`paper.md`, Section 4.2, Steps A.7–A.11):
iterates the logistic map once, computes `Φ = apa (sboxes k l m)`, computes
`C(i) = C(i - 1) ⊕ P(i) ⊕ Φ ⊕ L(q)` with `q = (i mod 65536) + 1`, and advances the logistic map
by `t = (C(i) mod 4) + 1` steps. -/
noncomputable def encryptPixelList
    (sboxes : Fin 1000 → Fin 16 → Fin 16 → BitVec 8)
    (apa : BitVec 8 → BitVec 8) (lam : ℝ) (latin : LatinSquare 256)
    (idx : ℕ) (x : ℝ) (cPrev : BitVec 8) : List (BitVec 8) → List (BitVec 8)
  | [] => []
  | p :: ps =>
    let x1 := logisticStep lam x
    let idx3 := selectSBoxIndices x1
    let phi := apa (sboxes idx3.1 idx3.2.1 idx3.2.2)
    let q : Fin (256 * 256) := ⟨(idx + 1) % (256 * 256), Nat.mod_lt _ (by decide)⟩
    let c := cPrev ^^^ p ^^^ phi ^^^ LatinSquare.toFlatByte latin q
    let t := c.toNat % 4 + 1
    let xNext := (logisticStep lam)^[t] x1
    c :: encryptPixelList sboxes apa lam latin (idx + 1) xNext c ps

/-- Pixel-by-pixel decryption loop (`paper.md`, Section 4.2, line 247):
synchronizes the chaotic logistic state forward using the received ciphertext pixel `C(i)` and
recovers `P(i) = C(i - 1) ⊕ C(i) ⊕ Φ ⊕ L(q)`. -/
noncomputable def decryptPixelList
    (sboxes : Fin 1000 → Fin 16 → Fin 16 → BitVec 8)
    (apa : BitVec 8 → BitVec 8) (lam : ℝ) (latin : LatinSquare 256)
    (idx : ℕ) (x : ℝ) (cPrev : BitVec 8) : List (BitVec 8) → List (BitVec 8)
  | [] => []
  | c :: cs =>
    let x1 := logisticStep lam x
    let idx3 := selectSBoxIndices x1
    let phi := apa (sboxes idx3.1 idx3.2.1 idx3.2.2)
    let q : Fin (256 * 256) := ⟨(idx + 1) % (256 * 256), Nat.mod_lt _ (by decide)⟩
    let p := cPrev ^^^ c ^^^ phi ^^^ LatinSquare.toFlatByte latin q
    let t := c.toNat % 4 + 1
    let xNext := (logisticStep lam)^[t] x1
    p :: decryptPixelList sboxes apa lam latin (idx + 1) xNext c cs

private theorem xor_cancel_four (a p b d : BitVec 8) :
    a ^^^ (a ^^^ p ^^^ b ^^^ d) ^^^ b ^^^ d = p := by
  have h1 : a ^^^ (a ^^^ p ^^^ b ^^^ d) = p ^^^ b ^^^ d := by
    rw [← BitVec.xor_assoc a (a ^^^ p ^^^ b) d, ← BitVec.xor_assoc a (a ^^^ p) b,
      ← BitVec.xor_assoc a a p, BitVec.xor_self, BitVec.zero_xor]
  rw [h1, BitVec.xor_assoc (p ^^^ b) d b, BitVec.xor_comm d b, ← BitVec.xor_assoc (p ^^^ b) b d,
    BitVec.xor_assoc p b b, BitVec.xor_self, BitVec.xor_zero, BitVec.xor_assoc, BitVec.xor_self,
    BitVec.xor_zero]

/-- Encryption preserves the number of pixels. -/
@[simp]
theorem length_encryptPixelList
    (sboxes : Fin 1000 → Fin 16 → Fin 16 → BitVec 8)
    (apa : BitVec 8 → BitVec 8) (lam : ℝ) (latin : LatinSquare 256)
    (idx : ℕ) (x : ℝ) (cPrev : BitVec 8) (ps : List (BitVec 8)) :
    (encryptPixelList sboxes apa lam latin idx x cPrev ps).length = ps.length := by
  induction ps generalizing idx x cPrev with
  | nil => rfl
  | cons p ps ih =>
    simp only [encryptPixelList, List.length_cons]
    exact congrArg Nat.succ (ih _ _ _)

/-- Decryption preserves the number of pixels. -/
@[simp]
theorem length_decryptPixelList
    (sboxes : Fin 1000 → Fin 16 → Fin 16 → BitVec 8)
    (apa : BitVec 8 → BitVec 8) (lam : ℝ) (latin : LatinSquare 256)
    (idx : ℕ) (x : ℝ) (cPrev : BitVec 8) (cs : List (BitVec 8)) :
    (decryptPixelList sboxes apa lam latin idx x cPrev cs).length = cs.length := by
  induction cs generalizing idx x cPrev with
  | nil => rfl
  | cons c cs ih =>
    simp only [decryptPixelList, List.length_cons]
    exact congrArg Nat.succ (ih _ _ _)

/-- Pixel-level decryption is an exact left inverse of pixel-level encryption. -/
theorem decryptPixelList_encryptPixelList
    (sboxes : Fin 1000 → Fin 16 → Fin 16 → BitVec 8)
    (apa : BitVec 8 → BitVec 8) (lam : ℝ) (latin : LatinSquare 256)
    (idx : ℕ) (x : ℝ) (cPrev : BitVec 8) (ps : List (BitVec 8)) :
    decryptPixelList sboxes apa lam latin idx x cPrev
      (encryptPixelList sboxes apa lam latin idx x cPrev ps) = ps := by
  induction ps generalizing idx x cPrev with
  | nil => rfl
  | cons p ps ih =>
    simp only [encryptPixelList, decryptPixelList, xor_cancel_four]
    exact congrArg (p :: ·) (ih _ _ _)

/-- Pixel-level decryption is an exact right inverse of pixel-level encryption. -/
theorem encryptPixelList_decryptPixelList
    (sboxes : Fin 1000 → Fin 16 → Fin 16 → BitVec 8)
    (apa : BitVec 8 → BitVec 8) (lam : ℝ) (latin : LatinSquare 256)
    (idx : ℕ) (x : ℝ) (cPrev : BitVec 8) (cs : List (BitVec 8)) :
    encryptPixelList sboxes apa lam latin idx x cPrev
      (decryptPixelList sboxes apa lam latin idx x cPrev cs) = cs := by
  induction cs generalizing idx x cPrev with
  | nil => rfl
  | cons c cs ih =>
    simp only [decryptPixelList, encryptPixelList, xor_cancel_four]
    exact congrArg (c :: ·) (ih _ _ _)

/-- Single-pixel plaintext sensitivity: if two plain pixel streams agree strictly before position
`pos` and differ at `pos`, their encrypted streams strictly differ at `pos`. -/
theorem encryptPixelList_ne_at_first_diff
    (sboxes : Fin 1000 → Fin 16 → Fin 16 → BitVec 8)
    (apa : BitVec 8 → BitVec 8) (lam : ℝ) (latin : LatinSquare 256)
    (idx : ℕ) (x : ℝ) (cPrev : BitVec 8) {ps₁ ps₂ : List (BitVec 8)}
    (pos : ℕ) (h1 : pos < ps₁.length) (h2 : pos < ps₂.length)
    (hpref : ∀ j (hj1 : j < ps₁.length) (hj2 : j < ps₂.length), j < pos → ps₁[j] = ps₂[j])
    (hdiff : ps₁[pos] ≠ ps₂[pos]) :
    (encryptPixelList sboxes apa lam latin idx x cPrev ps₁)[pos]'(by
      rw [length_encryptPixelList]; exact h1) ≠
    (encryptPixelList sboxes apa lam latin idx x cPrev ps₂)[pos]'(by
      rw [length_encryptPixelList]; exact h2) := by
  induction pos generalizing idx x cPrev ps₁ ps₂ with
  | zero =>
    cases ps₁ with
    | nil => simp at h1
    | cons a as =>
      cases ps₂ with
      | nil => simp at h2
      | cons b bs =>
        simp only [encryptPixelList, List.getElem_cons_zero]
        intro heq
        apply hdiff
        simp only [List.getElem_cons_zero]
        have h := congrArg (fun z ↦
          cPrev ^^^ z ^^^
            apa (sboxes (selectSBoxIndices (logisticStep lam x)).1
              (selectSBoxIndices (logisticStep lam x)).2.1
              (selectSBoxIndices (logisticStep lam x)).2.2) ^^^
            LatinSquare.toFlatByte latin ⟨(idx + 1) % (256 * 256), Nat.mod_lt _ (by decide)⟩) heq
        simpa only [xor_cancel_four] using h
  | succ k ih =>
    cases ps₁ with
    | nil => simp at h1
    | cons a as =>
      cases ps₂ with
      | nil => simp at h2
      | cons b bs =>
        have hab : a = b := hpref 0 (Nat.succ_pos _) (Nat.succ_pos _) (Nat.succ_pos k)
        subst hab
        simp only [encryptPixelList, List.getElem_cons_succ]
        exact ih (idx + 1) _ _ (Nat.lt_of_succ_lt_succ h1) (Nat.lt_of_succ_lt_succ h2)
          (fun j hj1 hj2 hjk ↦
            hpref (j + 1) (Nat.succ_lt_succ hj1) (Nat.succ_lt_succ hj2) (Nat.succ_lt_succ hjk))
          hdiff

/-- Pixel-level encryption on fixed-length `Fin L → BitVec 8` arrays. -/
noncomputable def encryptPixels1D {L : ℕ}
    (sboxes : Fin 1000 → Fin 16 → Fin 16 → BitVec 8)
    (apa : BitVec 8 → BitVec 8) (lam : ℝ) (latin : LatinSquare 256)
    (x : ℝ) (c0 : BitVec 8) (arr : Fin L → BitVec 8) : Fin L → BitVec 8 :=
  let out := encryptPixelList sboxes apa lam latin 0 x c0 (List.ofFn arr)
  fun i ↦ out[i.val]'(by rw [length_encryptPixelList, List.length_ofFn]; exact i.isLt)

/-- Pixel-level decryption on fixed-length `Fin L → BitVec 8` arrays. -/
noncomputable def decryptPixels1D {L : ℕ}
    (sboxes : Fin 1000 → Fin 16 → Fin 16 → BitVec 8)
    (apa : BitVec 8 → BitVec 8) (lam : ℝ) (latin : LatinSquare 256)
    (x : ℝ) (c0 : BitVec 8) (arr : Fin L → BitVec 8) : Fin L → BitVec 8 :=
  let out := decryptPixelList sboxes apa lam latin 0 x c0 (List.ofFn arr)
  fun i ↦ out[i.val]'(by rw [length_decryptPixelList, List.length_ofFn]; exact i.isLt)

private theorem ofFn_getElem_eq {α : Type*} {L : ℕ} (xs : List α) (hlen : xs.length = L) :
    List.ofFn (fun i : Fin L ↦ xs[i.val]'(hlen ▸ i.isLt)) = xs := by
  apply List.ext_getElem
  · simp [hlen]
  · intro i hi1 hi2
    simp

/-- `decryptPixels1D` is a left inverse of `encryptPixels1D`. -/
theorem decryptPixels1D_encryptPixels1D {L : ℕ}
    (sboxes : Fin 1000 → Fin 16 → Fin 16 → BitVec 8)
    (apa : BitVec 8 → BitVec 8) (lam : ℝ) (latin : LatinSquare 256)
    (x : ℝ) (c0 : BitVec 8) (arr : Fin L → BitVec 8) :
    decryptPixels1D sboxes apa lam latin x c0
      (encryptPixels1D sboxes apa lam latin x c0 arr) = arr := by
  funext i
  simp only [decryptPixels1D, encryptPixels1D]
  have hof : List.ofFn (fun j : Fin L ↦
      (encryptPixelList sboxes apa lam latin 0 x c0 (List.ofFn arr))[j.val]'(by
        rw [length_encryptPixelList, List.length_ofFn]; exact j.isLt)) =
      encryptPixelList sboxes apa lam latin 0 x c0 (List.ofFn arr) :=
    ofFn_getElem_eq _ (by rw [length_encryptPixelList, List.length_ofFn])
  simp_rw [hof, decryptPixelList_encryptPixelList]
  simp

/-- `decryptPixels1D` is a right inverse of `encryptPixels1D`. -/
theorem encryptPixels1D_decryptPixels1D {L : ℕ}
    (sboxes : Fin 1000 → Fin 16 → Fin 16 → BitVec 8)
    (apa : BitVec 8 → BitVec 8) (lam : ℝ) (latin : LatinSquare 256)
    (x : ℝ) (c0 : BitVec 8) (arr : Fin L → BitVec 8) :
    encryptPixels1D sboxes apa lam latin x c0
      (decryptPixels1D sboxes apa lam latin x c0 arr) = arr := by
  funext i
  simp only [encryptPixels1D, decryptPixels1D]
  have hof : List.ofFn (fun j : Fin L ↦
      (decryptPixelList sboxes apa lam latin 0 x c0 (List.ofFn arr))[j.val]'(by
        rw [length_decryptPixelList, List.length_ofFn]; exact j.isLt)) =
      decryptPixelList sboxes apa lam latin 0 x c0 (List.ofFn arr) :=
    ofFn_getElem_eq _ (by rw [length_decryptPixelList, List.length_ofFn])
  simp_rw [hof, encryptPixelList_decryptPixelList]
  simp

/-! ### Full `β`-Round Image Encryption & Decryption (Steps A.1–A.13 & Line 247) -/

/-- Mutable key state `(x(0), C(0), K)` input at Step A.2 and updated per round at Step A.4
(`paper.md`, Section 4.2, Steps A.2, A.4, A.6). -/
@[ext]
structure ExternalKeyState where
  /-- Logistic map initial condition `x(0)` (`paper.md`, Step A.2). -/
  x0 : ℝ
  /-- Initial CBC feedback byte `C(0)` (`paper.md`, Step A.2). -/
  c0 : BitVec 8
  /-- External 256-bit Latin square key `K : BitVec 256` (`paper.md`, Section 3.4 & Step A.2). -/
  latinKey : BitVec 256

/-- Computable Step A.4 update on the discrete key components `(C(0), K)` using round counter `r`.
(`paper.md`, Step A.4 states "Update the key components `x(0)`, `C(0)` and `K` using current count
`r`" without fixing a single algebraic formula; this concrete update mixes all 256 bits of `K`,
`C(0)`, and `r`.) -/
@[expose]
def defaultStepA4ByteKey (r : ℕ) (c0 : BitVec 8) (latinKey : BitVec 256) :
    BitVec 8 × BitVec 256 :=
  let kb := (keyByte256 latinKey ⟨r % 32, Nat.mod_lt _ (by decide)⟩).toNat
  let c0' := BitVec.ofNat 8 (c0.toNat + kb + r + 1)
  let s := 8 * (r % 32) + c0.toNat % 8 + 1
  let kRot := (latinKey.toNat * 2 ^ s + latinKey.toNat / 2 ^ (256 - s)) % 2 ^ 256
  let k' := BitVec.ofNat 256 (kRot + (r + 1) * 0x9E3779B97F4A7C159E3779B97F4A7C15)
  (c0', k')

/-- Concrete Step A.4 round-key update rule updating `(x(0), C(0), K)` using round counter `r`
(`paper.md`, Section 4.2, Step A.4). Advances `x(0)` by one logistic step `logisticStep lam` (which
preserves `(0, 1)` for `λ ∈ (0, 4)`) and updates `(C(0), K)` via `defaultStepA4ByteKey`. -/
noncomputable def defaultStepA4Update (lam : ℝ) (r : ℕ) (st : ExternalKeyState) :
    ExternalKeyState :=
  let ck := defaultStepA4ByteKey r st.c0 st.latinKey
  { x0 := logisticStep lam st.x0
    c0 := ck.1
    latinKey := ck.2 }

/-- Chaotic state update of `defaultStepA4Update`. -/
@[simp]
theorem defaultStepA4Update_x0 (lam : ℝ) (r : ℕ) (st : ExternalKeyState) :
    (defaultStepA4Update lam r st).x0 = logisticStep lam st.x0 := by rfl

/-- Initial CBC feedback byte update of `defaultStepA4Update`. -/
@[simp]
theorem defaultStepA4Update_c0 (lam : ℝ) (r : ℕ) (st : ExternalKeyState) :
    (defaultStepA4Update lam r st).c0 = (defaultStepA4ByteKey r st.c0 st.latinKey).1 := by rfl

/-- 256-bit Latin square key update of `defaultStepA4Update`. -/
@[simp]
theorem defaultStepA4Update_latinKey (lam : ℝ) (r : ℕ) (st : ExternalKeyState) :
    (defaultStepA4Update lam r st).latinKey =
      (defaultStepA4ByteKey r st.c0 st.latinKey).2 := by rfl

/-- Iterated Step A.4 key schedule: applies `updateKey (j + 1)` for `j = 0, …, r`, yielding the
active `(x(0), C(0), K)` state for 0-based round index `r` (1-based round count `1, …, r + 1` in
Steps A.3–A.4). -/
def roundKeyState (updateKey : ℕ → ExternalKeyState → ExternalKeyState)
    (init : ExternalKeyState) : ℕ → ExternalKeyState
  | 0 => updateKey 1 init
  | r + 1 => updateKey (r + 2) (roundKeyState updateKey init r)

/-- Zero-round equation for `roundKeyState`. -/
@[simp]
theorem roundKeyState_zero (updateKey : ℕ → ExternalKeyState → ExternalKeyState)
    (init : ExternalKeyState) :
    roundKeyState updateKey init 0 = updateKey 1 init := by rfl

/-- Successor-round equation for `roundKeyState`. -/
@[simp]
theorem roundKeyState_succ (updateKey : ℕ → ExternalKeyState → ExternalKeyState)
    (init : ExternalKeyState) (r : ℕ) :
    roundKeyState updateKey init (r + 1) =
      updateKey (r + 2) (roundKeyState updateKey init r) := by rfl

/-- Under `defaultStepA4Update lam`, the `r`-th round `x(0)` equals `logisticIter lam init.x0
(r + 1)`. -/
@[simp]
theorem roundKeyState_defaultStepA4Update_x0 {lam : ℝ} (init : ExternalKeyState) :
    ∀ r : ℕ, (roundKeyState (defaultStepA4Update lam) init r).x0 =
      logisticIter lam init.x0 (r + 1) := by
  intro r
  induction r with
  | zero => rw [roundKeyState_zero, defaultStepA4Update_x0, logisticIter_succ lam init.x0 0,
      logisticIter_zero]
  | succ r ih =>
    rw [roundKeyState_succ, defaultStepA4Update_x0, ih, ← logisticIter_succ]

/-- For `λ ∈ (0, 4)` and initial `x(0) ∈ (0, 1)`, `defaultStepA4Update` keeps every round's `x(0)`
strictly inside `(0, 1)`. -/
theorem roundKeyState_defaultStepA4Update_x0_mem_Ioo {lam : ℝ} (hlam : lam ∈ Set.Ioo (0 : ℝ) 4)
    {init : ExternalKeyState} (hx0 : init.x0 ∈ Set.Ioo (0 : ℝ) 1) (r : ℕ) :
    (roundKeyState (defaultStepA4Update lam) init r).x0 ∈ Set.Ioo (0 : ℝ) 1 := by
  rw [roundKeyState_defaultStepA4Update_x0]
  exact logisticIter_mem_Ioo hlam hx0 (r + 1)

/-- Per-round key components updated at Step A.4 (`x(0)`, `C(0)`, and the `256 × 256` keyed
Latin square generated from `K` at Step A.6). -/
@[ext]
structure RoundKey where
  /-- Round initial condition `x(0)` of the chaotic logistic map. -/
  x0 : ℝ
  /-- Round initial cipher-block-chaining pixel `C(0)`. -/
  c0 : BitVec 8
  /-- Round `256 × 256` keyed Latin square (`paper.md`, Step A.6). -/
  latin : LatinSquare 256

/-- Complete secret key configuration of the Section 4.2 chaotic dynamic S-box image cipher. -/
@[ext]
structure CipherKey where
  /-- Number of encryption rounds `β` (`paper.md`, Step A.2). -/
  rounds : ℕ
  /-- Logistic map control parameter `λ` (`paper.md`, Section 3.1). -/
  lam : ℝ
  /-- Bank of `1000` dynamic `16 × 16` S-boxes (`paper.md`, Step A.1). -/
  sboxes : Fin 1000 → Fin 16 → Fin 16 → BitVec 8
  /-- Nonlinear APA transformation applied at Step A.8. -/
  apa : BitVec 8 → BitVec 8
  /-- Key schedule yielding round-updated `(x(0), C(0), L)` for round index `r` (Step A.4). -/
  roundSchedule : ℕ → RoundKey

/-- External-key cipher configuration modeling Steps A.1–A.6 directly from the 256-bit external
Latin square key `K : BitVec 256`, Step A.4 round-key update `updateKey`, and Step A.6
`256 × 256` Latin square generator `latinGen`. -/
structure ExternalCipherConfig where
  /-- Number of encryption rounds `β` (`paper.md`, Step A.2). -/
  rounds : ℕ
  /-- Logistic map control parameter `λ` (`paper.md`, Section 3.1). -/
  lam : ℝ
  /-- Bank of `1000` dynamic `16 × 16` S-boxes (`paper.md`, Step A.1). -/
  sboxes : Fin 1000 → Fin 16 → Fin 16 → BitVec 8
  /-- Nonlinear APA transformation applied at Step A.8. -/
  apa : BitVec 8 → BitVec 8
  /-- Initial Step A.2 secret key state `(x(0), C(0), K)` with `K : BitVec 256`. -/
  initKey : ExternalKeyState
  /-- Step A.4 round-key update rule `(r, state) ↦ state'` (`paper.md`, Step A.4). -/
  updateKey : ℕ → ExternalKeyState → ExternalKeyState
  /-- Step A.6 `256 × 256` keyed Latin square generator from `K : BitVec 256`. -/
  latinGen : BitVec 256 → LatinSquare 256

/-- Derive the round `r` `RoundKey` from an `ExternalCipherConfig` via Steps A.4 and A.6. -/
def ExternalCipherConfig.roundKeyAt (cfg : ExternalCipherConfig) (r : ℕ) : RoundKey :=
  let st := roundKeyState cfg.updateKey cfg.initKey r
  { x0 := st.x0
    c0 := st.c0
    latin := cfg.latinGen st.latinKey }

/-- Round `x(0)` coordinate of `ExternalCipherConfig.roundKeyAt`. -/
@[simp]
theorem ExternalCipherConfig.roundKeyAt_x0 (cfg : ExternalCipherConfig) (r : ℕ) :
    (cfg.roundKeyAt r).x0 = (roundKeyState cfg.updateKey cfg.initKey r).x0 := by rfl

/-- Round `C(0)` coordinate of `ExternalCipherConfig.roundKeyAt`. -/
@[simp]
theorem ExternalCipherConfig.roundKeyAt_c0 (cfg : ExternalCipherConfig) (r : ℕ) :
    (cfg.roundKeyAt r).c0 = (roundKeyState cfg.updateKey cfg.initKey r).c0 := by rfl

/-- Round keyed Latin square of `ExternalCipherConfig.roundKeyAt`. -/
@[simp]
theorem ExternalCipherConfig.roundKeyAt_latin (cfg : ExternalCipherConfig) (r : ℕ) :
    (cfg.roundKeyAt r).latin =
      cfg.latinGen (roundKeyState cfg.updateKey cfg.initKey r).latinKey := by rfl

/-- Compile an `ExternalCipherConfig` into a `CipherKey` driving the multi-round cipher. -/
def ExternalCipherConfig.toCipherKey (cfg : ExternalCipherConfig) : CipherKey where
  rounds := cfg.rounds
  lam := cfg.lam
  sboxes := cfg.sboxes
  apa := cfg.apa
  roundSchedule := cfg.roundKeyAt

/-- Round count of `ExternalCipherConfig.toCipherKey`. -/
@[simp]
theorem ExternalCipherConfig.toCipherKey_rounds (cfg : ExternalCipherConfig) :
    cfg.toCipherKey.rounds = cfg.rounds := by rfl

/-- Logistic parameter of `ExternalCipherConfig.toCipherKey`. -/
@[simp]
theorem ExternalCipherConfig.toCipherKey_lam (cfg : ExternalCipherConfig) :
    cfg.toCipherKey.lam = cfg.lam := by rfl

/-- Dynamic S-box bank of `ExternalCipherConfig.toCipherKey`. -/
@[simp]
theorem ExternalCipherConfig.toCipherKey_sboxes (cfg : ExternalCipherConfig) :
    cfg.toCipherKey.sboxes = cfg.sboxes := by rfl

/-- APA map of `ExternalCipherConfig.toCipherKey`. -/
@[simp]
theorem ExternalCipherConfig.toCipherKey_apa (cfg : ExternalCipherConfig) :
    cfg.toCipherKey.apa = cfg.apa := by rfl

/-- Round schedule of `ExternalCipherConfig.toCipherKey`. -/
@[simp]
theorem ExternalCipherConfig.toCipherKey_roundSchedule (cfg : ExternalCipherConfig) :
    cfg.toCipherKey.roundSchedule = cfg.roundKeyAt := by rfl

/-- Single round of image encryption (Steps A.4–A.12): flatten `M × N` image, run CBC chaotic
pixel substitution, reshape to `M × N`, and apply `geomEncrypt` (yielding `N × M`). -/
noncomputable def encryptRound {M N : ℕ} (key : CipherKey) (r : ℕ) (img : Image M N) :
    Image N M :=
  let rk := key.roundSchedule r
  geomEncrypt (unflattenImage
    (encryptPixels1D key.sboxes key.apa key.lam rk.latin rk.x0 rk.c0 (flattenImage img)))

/-- Single round of image decryption (`paper.md`, Section 4.2, line 247): apply `geomDecrypt`
(`N × M → M × N`), flatten, run synchronized pixel decryption, and reshape back to `M × N`. -/
noncomputable def decryptRound {M N : ℕ} (key : CipherKey) (r : ℕ) (img : Image N M) :
    Image M N :=
  let rk := key.roundSchedule r
  unflattenImage
    (decryptPixels1D key.sboxes key.apa key.lam rk.latin rk.x0 rk.c0
      (flattenImage (geomDecrypt img)))

/-- Single-round decryption is an exact left inverse of single-round encryption for arbitrary
dimensions `M × N`. -/
theorem decryptRound_encryptRound {M N : ℕ} (key : CipherKey) (r : ℕ) (img : Image M N) :
    decryptRound key r (encryptRound key r img) = img := by
  rcases key with ⟨rounds, lam, sboxes, apa, roundSchedule⟩
  simp only [decryptRound, encryptRound, geomDecrypt_geomEncrypt, flattenImage_unflattenImage,
    decryptPixels1D_encryptPixels1D, unflattenImage_flattenImage]

/-- Single-round decryption is an exact right inverse of single-round encryption for arbitrary
dimensions `M × N`. -/
theorem encryptRound_decryptRound {M N : ℕ} (key : CipherKey) (r : ℕ) (img : Image N M) :
    encryptRound key r (decryptRound key r img) = img := by
  rcases key with ⟨rounds, lam, sboxes, apa, roundSchedule⟩
  simp only [encryptRound, decryptRound, flattenImage_unflattenImage,
    encryptPixels1D_decryptPixels1D, unflattenImage_flattenImage, geomEncrypt_geomDecrypt]

/-- Apply `count` forward rounds starting from round index `start` on a square `N × N` image. -/
noncomputable def encryptRoundsAux {N : ℕ} (key : CipherKey) :
    ℕ → ℕ → Image N N → Image N N
  | _, 0, img => img
  | start, count + 1, img =>
    encryptRoundsAux key (start + 1) count (encryptRound key start img)

/-- Apply `count` reverse rounds ending down at round index `start` on a square `N × N` image
(`paper.md`, Section 4.2, line 247: "start with the last round first"). -/
noncomputable def decryptRoundsAux {N : ℕ} (key : CipherKey) :
    ℕ → ℕ → Image N N → Image N N
  | _, 0, img => img
  | start, count + 1, img =>
    decryptRound key start (decryptRoundsAux key (start + 1) count img)

/-- Full `β`-round image encryption on square `N × N` images (`paper.md`, Section 4.2,
Steps A.1–A.13). -/
noncomputable def encryptImage {N : ℕ} (key : CipherKey) (img : Image N N) : Image N N :=
  encryptRoundsAux key 0 key.rounds img

/-- Full `β`-round image decryption on square `N × N` images (`paper.md`, Section 4.2,
line 247). -/
noncomputable def decryptImage {N : ℕ} (key : CipherKey) (img : Image N N) : Image N N :=
  decryptRoundsAux key 0 key.rounds img

private theorem decryptRoundsAux_encryptRoundsAux {N : ℕ} (key : CipherKey) :
    ∀ (count start : ℕ) (img : Image N N),
      decryptRoundsAux key start count (encryptRoundsAux key start count img) = img
  | 0, _, _ => rfl
  | count + 1, start, img => by
    simp only [encryptRoundsAux, decryptRoundsAux]
    rw [decryptRoundsAux_encryptRoundsAux key count (start + 1), decryptRound_encryptRound]

private theorem encryptRoundsAux_decryptRoundsAux {N : ℕ} (key : CipherKey) :
    ∀ (count start : ℕ) (img : Image N N),
      encryptRoundsAux key start count (decryptRoundsAux key start count img) = img
  | 0, _, _ => rfl
  | count + 1, start, img => by
    simp only [decryptRoundsAux, encryptRoundsAux]
    rw [encryptRound_decryptRound, encryptRoundsAux_decryptRoundsAux key count (start + 1)]

/-- Main encryption-decryption correctness theorem (`paper.md`, Section 4.2, line 247):
for every secret key `key` and square `N × N` plain-image `img`, decrypting the `β`-round
encrypted image recovers `img` exactly. -/
theorem decryptImage_encryptImage {N : ℕ} (key : CipherKey) (img : Image N N) :
    decryptImage key (encryptImage key img) = img :=
  decryptRoundsAux_encryptRoundsAux key key.rounds 0 img

/-- Right-inverse correctness theorem: encrypting a decrypted `N × N` cipher-image recovers it. -/
theorem encryptImage_decryptImage {N : ℕ} (key : CipherKey) (img : Image N N) :
    encryptImage key (decryptImage key img) = img :=
  encryptRoundsAux_decryptRoundsAux key key.rounds 0 img

/-- Full `β`-round encryption packaged as a bijection `Image N N ≃ Image N N`. -/
noncomputable def encryptImageEquiv {N : ℕ} (key : CipherKey) : Image N N ≃ Image N N where
  toFun := encryptImage key
  invFun := decryptImage key
  left_inv := decryptImage_encryptImage key
  right_inv := encryptImage_decryptImage key

/-- The `β`-round image cipher instantiated as a `Cslib.Crypto.Protocols.PerfectSecrecy.EncScheme`
for any key-generation distribution `gen : PMF CipherKey`. -/
noncomputable def imageEncScheme (N : ℕ) (gen : PMF CipherKey) :
    Cslib.Crypto.Protocols.PerfectSecrecy.EncScheme (Image N N) CipherKey (Image N N) :=
  Cslib.Crypto.Protocols.PerfectSecrecy.EncScheme.ofPure gen
    (encryptImage (N := N)) (decryptImage (N := N))
    (fun k ↦ decryptImage_encryptImage k)

/-! ### General Rectangular `M × N` Multi-Round Alternation (Formalization Note for Step A.12) -/

/-- Dimension type after `r` rounds of rectangular `M × N` encryption, tracking the left-diagonal
transpose swap (`M × N ↔ N × M`) at each Step A.12. -/
def RectImage (M N : ℕ) : ℕ → Type
  | 0 => Image M N
  | r + 1 => RectImage N M r

/-- Forward multi-round encryption on general rectangular `M × N` images. -/
noncomputable def encryptImageRectAux (key : CipherKey) :
    ∀ {M N : ℕ}, ℕ → (count : ℕ) → Image M N → RectImage M N count
  | _, _, _, 0, img => img
  | _, _, start, count + 1, img =>
    encryptImageRectAux key (start + 1) count (encryptRound key start img)

/-- Reverse multi-round decryption on general rectangular `M × N` images. -/
noncomputable def decryptImageRectAux (key : CipherKey) :
    ∀ {M N : ℕ}, ℕ → (count : ℕ) → RectImage M N count → Image M N
  | _, _, _, 0, img => img
  | _, _, start, count + 1, img =>
    decryptRound key start (decryptImageRectAux key (start + 1) count img)

/-- Multi-round rectangular encryption-decryption invertibility for arbitrary `M × N`. -/
theorem decryptImageRect_encryptImageRect {M N : ℕ} (key : CipherKey) (img : Image M N) :
    decryptImageRectAux key 0 key.rounds (encryptImageRectAux key 0 key.rounds img) = img := by
  suffices h : ∀ (count M N start : ℕ) (im : Image M N),
      decryptImageRectAux key start count (encryptImageRectAux key start count im) = im from
    h key.rounds M N 0 img
  intro count
  induction count with
  | zero => intro M N start im; rfl
  | succ k ih =>
    intro M N start im
    simp only [encryptImageRectAux, decryptImageRectAux]
    rw [ih N M (start + 1), decryptRound_encryptRound]

/-! ### Non-Degenerate Witness at Section 5 Simulation Parameters (`paper.md`, line 251) -/

/-- The exact 256-bit external Latin square key `K` from Section 5 (`paper.md`, line 251):
`'12A34F56E78D90C31B72AF4835DC0981237654CD185A3FEB01CAE7259018FD14'`. -/
@[expose]
def section5ExternalKey : BitVec 256 :=
  0x12A34F56E78D90C31B72AF4835DC0981237654CD185A3FEB01CAE7259018FD14#256

/-- External-key configuration instantiated at the Section 5 simulation parameters (`paper.md`,
line 251): `x(0) = 0.23456`, `λ = 3.99`, `β = 4`, 256-bit key `K = section5ExternalKey`,
Cui–Cao APA S-box, `1000` PWLCM dynamic S-boxes, Step A.4 round update `defaultStepA4Update`, and
Step A.6 256-bit keyed Latin square `keyedLatinSquare256`. -/
noncomputable def section5Config : ExternalCipherConfig where
  rounds := 4
  lam := 399 / 100
  sboxes := dynamicSBoxBank (2 / 5) (1 / 3) 50 2
  apa := apaSBoxCuiCaoByte
  initKey :=
    { x0 := (23456 / 100000 : ℝ)
      c0 := 0x5A#8
      latinKey := section5ExternalKey }
  updateKey := defaultStepA4Update (399 / 100)
  latinGen := keyedLatinSquare256

/-- Round count `β = 4` of `section5Config`. -/
@[simp]
theorem section5Config_rounds : section5Config.rounds = 4 := by
  rfl

/-- Logistic parameter `λ = 3.99` of `section5Config`. -/
@[simp]
theorem section5Config_lam : section5Config.lam = 399 / 100 := by
  rfl

/-- Dynamic S-box bank of `section5Config`. -/
@[simp]
theorem section5Config_sboxes : section5Config.sboxes = dynamicSBoxBank (2 / 5) (1 / 3) 50 2 := by
  rfl

/-- APA map of `section5Config`. -/
@[simp]
theorem section5Config_apa : section5Config.apa = apaSBoxCuiCaoByte := by
  rfl

/-- Initial Step A.2 key state `(0.23456, 0x5A, section5ExternalKey)` of `section5Config`. -/
@[simp]
theorem section5Config_initKey :
    section5Config.initKey =
      { x0 := (23456 / 100000 : ℝ), c0 := 0x5A#8, latinKey := section5ExternalKey } := by
  rfl

/-- Step A.4 update rule of `section5Config`. -/
@[simp]
theorem section5Config_updateKey : section5Config.updateKey = defaultStepA4Update (399 / 100) := by
  rfl

/-- Step A.6 256-bit Latin square generator of `section5Config`. -/
@[simp]
theorem section5Config_latinGen : section5Config.latinGen = keyedLatinSquare256 := by
  rfl

/-- Concrete `CipherKey` compiled from `section5Config` at the Section 5 simulation parameters
(`paper.md`, line 251). -/
noncomputable def section5Key : CipherKey :=
  section5Config.toCipherKey

/-- Unfolding `section5Key` as `section5Config.toCipherKey`. -/
theorem section5Key_eq : section5Key = section5Config.toCipherKey := by
  rfl

/-- Round count `β = 4` of `section5Key`. -/
@[simp]
theorem section5Key_rounds : section5Key.rounds = 4 := by
  rfl

/-- Logistic parameter `λ = 3.99` of `section5Key`. -/
@[simp]
theorem section5Key_lam : section5Key.lam = 399 / 100 := by
  rfl

/-- Dynamic S-box bank of `section5Key`. -/
@[simp]
theorem section5Key_sboxes : section5Key.sboxes = dynamicSBoxBank (2 / 5) (1 / 3) 50 2 := by
  rfl

/-- APA map of `section5Key`. -/
@[simp]
theorem section5Key_apa : section5Key.apa = apaSBoxCuiCaoByte := by
  rfl

/-- Round schedule of `section5Key`. -/
@[simp]
theorem section5Key_roundSchedule (r : ℕ) :
    section5Key.roundSchedule r = section5Config.roundKeyAt r := by
  rfl

/-- Non-degenerate joint-hypothesis witness for the Section 4.2 cipher at the Section 5 simulation
parameters (`256 × 256` images, `λ = 3.99 ∈ (3.57, 4)`, round-0 `x(0) ∈ (0, 1)`, `β = 4`,
all `1000` S-boxes bijective, APA S-box bijective, and exact round-trip decryption). -/
theorem section5Key_nondegenerate (img : Image 256 256) :
    (357 / 100 : ℝ) < section5Key.lam ∧ section5Key.lam < 4 ∧
      (0 : ℝ) < (section5Key.roundSchedule 0).x0 ∧ (section5Key.roundSchedule 0).x0 < 1 ∧
      section5Key.rounds = 4 ∧
      (∀ k : Fin 1000, Function.Bijective
        (fun rc : Fin 16 × Fin 16 ↦ section5Key.sboxes k rc.1 rc.2)) ∧
      Function.Bijective section5Key.apa ∧
      decryptImage section5Key (encryptImage section5Key img) = img := by
  have hx0 : (section5Key.roundSchedule 0).x0 ∈ Set.Ioo (0 : ℝ) 1 :=
    roundKeyState_defaultStepA4Update_x0_mem_Ioo
      (⟨by norm_num, by norm_num⟩ : (399 / 100 : ℝ) ∈ Set.Ioo 0 4)
      (init := section5Config.initKey)
      (⟨by norm_num, by norm_num⟩ : (23456 / 100000 : ℝ) ∈ Set.Ioo 0 1) 0
  refine ⟨?_, ?_, hx0.1, hx0.2, rfl, ?_, ?_, decryptImage_encryptImage section5Key img⟩
  · change (357 / 100 : ℝ) < 399 / 100; norm_num
  · change (399 / 100 : ℝ) < 4; norm_num
  · intro k; exact dynamicSBoxBank_bijective (2 / 5) (1 / 3) 50 2 k
  · exact apaSBoxCuiCaoByte_bijective

/-- Strong Section 5 witness verifying the initial 256-bit key `K`, chaotic `x(0) ∈ (0, 1)` across
all rounds, nontrivial round-keyed `256 × 256` Latin squares (distinct from `cyclicLatinSquare 256`
and distinct across consecutive rounds `0` and `1`), and exact multi-round invertibility. -/
theorem section5Config_nondegenerate (img : Image 256 256) :
    section5Config.initKey.latinKey = section5ExternalKey ∧
      (∀ r : ℕ, (section5Key.roundSchedule r).x0 ∈ Set.Ioo (0 : ℝ) 1) ∧
      (section5Key.roundSchedule 0).latin ≠ cyclicLatinSquare 256 ∧
      (section5Key.roundSchedule 0).latin ≠ (section5Key.roundSchedule 1).latin ∧
      decryptImage section5Key (encryptImage section5Key img) = img := by
  have hl0 : (section5Key.roundSchedule 0).latin 0 0 = 169 := by
    change (keyedLatinSquare256 (defaultStepA4ByteKey 1 0x5A#8 section5ExternalKey).2) 0 0 = 169
    exact keyedLatinSquare256_entry_zero _ 192 155 169 (by decide) (by decide) (by decide)
  have hl1 : (section5Key.roundSchedule 1).latin 0 0 = 68 := by
    change (keyedLatinSquare256
      (defaultStepA4ByteKey 2
        (defaultStepA4ByteKey 1 0x5A#8 section5ExternalKey).1
        (defaultStepA4ByteKey 1 0x5A#8 section5ExternalKey).2).2) 0 0 = 68
    exact keyedLatinSquare256_entry_zero _ 155 154 68 (by decide) (by decide) (by decide)
  refine ⟨rfl, ?_, ?_, ?_, decryptImage_encryptImage section5Key img⟩
  · intro r
    exact roundKeyState_defaultStepA4Update_x0_mem_Ioo
      (⟨by norm_num, by norm_num⟩ : (399 / 100 : ℝ) ∈ Set.Ioo 0 4)
      (init := section5Config.initKey)
      (⟨by norm_num, by norm_num⟩ : (23456 / 100000 : ℝ) ∈ Set.Ioo 0 1) r
  · intro h
    have h00 : (section5Key.roundSchedule 0).latin 0 0 = (cyclicLatinSquare 256) 0 0 := by
      rw [h]
    rw [hl0, cyclicLatinSquare_entry] at h00
    revert h00
    decide
  · intro h
    have h00 : (section5Key.roundSchedule 0).latin 0 0 =
        (section5Key.roundSchedule 1).latin 0 0 := by
      rw [h]
    rw [hl0, hl1] at h00
    revert h00
    decide

end Papers.arxiv_1709_07620
