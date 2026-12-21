import Accuracy.Optimal.Precision.Endpoint

/-!
# Spectator and change-of-index rules for isometric matrices

The live register at a cut can have an arbitrary basis. The lemmas
below record the permutations used to move a private apparatus past
the visible part of a query.
-/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Precision

open QIT Matrix Lower Lower.Frame
open scoped ComplexConjugate Matrix.Norms.L2Operator

variable {k K : ℕ}
open scoped Kronecker

namespace Iso

variable {U V W X Y Z : Type} [Fintype U] [Fintype V] [Fintype W]
    [Fintype X] [Fintype Y] [Fintype Z]

omit [Fintype U] [Fintype V] [Fintype X] [Fintype Y] in
def perm (M : Matrix U V ℂ) (e : X ≃ U) (f : Y ≃ V) : Matrix X Y ℂ :=
  Matrix.of fun x y => M (e x) (f y)

omit [Fintype V] [Fintype Y] in
theorem perm_gram (M N : Matrix U V ℂ) (e : X ≃ U) (f : Y ≃ V) :
    (perm M e f)ᴴ * perm N e f = perm (Mᴴ * N) f f := by
  ext x y
  simp only [perm, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply]
  exact e.sum_comp (fun u => star (M u (f x)) * N u (f y))

omit [Fintype V] [Fintype Y] in
theorem perm_iso [DecidableEq V] [DecidableEq Y] {M : Matrix U V ℂ}
    (hm : Mᴴ * M = 1) (e : X ≃ U) (f : Y ≃ V) :
    (perm M e f)ᴴ * perm M e f = 1 := by
  rw [perm_gram,hm]
  ext i j
  simp [perm,Matrix.one_apply]

omit [Fintype Z] in
theorem chain [DecidableEq Z] [DecidableEq Y] {A : Matrix X Y ℂ} {B : Matrix Y Z ℂ}
    (ha : Aᴴ * A = 1) (hb : Bᴴ * B = 1) : (A*B)ᴴ * (A*B) = 1 := by
  rw [Matrix.conjTranspose_mul,Matrix.mul_assoc,← Matrix.mul_assoc Aᴴ,ha,Matrix.one_mul,hb]

omit [Fintype V] [Fintype Y] in
theorem prod [DecidableEq V] [DecidableEq Y] {A : Matrix U V ℂ} {B : Matrix X Y ℂ}
    (ha : Aᴴ * A = 1) (hb : Bᴴ * B = 1) : (A ⊗ₖ B)ᴴ * (A ⊗ₖ B) = 1 := by
  rw [Matrix.conjTranspose_kronecker,← Matrix.mul_kronecker_mul,ha,hb,
    Matrix.one_kronecker_one]

omit [Fintype V] in
theorem right (W : Type) [Fintype W] [DecidableEq W] [DecidableEq V] {A : Matrix U V ℂ}
    (ha : Aᴴ * A = 1) :
    (A ⊗ₖ (1 : CMatrix W))ᴴ * (A ⊗ₖ (1 : CMatrix W)) = 1 := prod ha (by simp)

omit [Fintype V] in
theorem left (W : Type) [Fintype W] [DecidableEq W] [DecidableEq V] {A : Matrix U V ℂ}
    (ha : Aᴴ * A = 1) :
    ((1 : CMatrix W) ⊗ₖ A)ᴴ * ((1 : CMatrix W) ⊗ₖ A) = 1 := prod (by simp) ha

def expose (A : W → Matrix U V ℂ) : Matrix (W × U) V ℂ :=
  Matrix.of fun x v => A x.1 x.2 v

omit [Fintype V] in
theorem expose_gram (A B : W → Matrix U V ℂ) :
    (expose A)ᴴ * expose B = ∑ w, (A w)ᴴ * B w := by
  ext x y
  simp only [expose, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Fintype.sum_prod_type, Matrix.of_apply, Matrix.sum_apply]

omit [Fintype V] in
theorem expose_iso [DecidableEq V] {A : W → Matrix U V ℂ}
    (h : ∑ w, (A w)ᴴ * A w = 1) : (expose A)ᴴ * expose A = 1 := by
  rw [expose_gram,h]

omit [Fintype Z] in
theorem pull_chain [DecidableEq Y] {A : Matrix X Y ℂ}
    (ha : Aᴴ * A = 1) (B C : Matrix Y Z ℂ) :
    (A*B)ᴴ * (A*C) = Bᴴ * C := by
  rw [Matrix.conjTranspose_mul,Matrix.mul_assoc,← Matrix.mul_assoc Aᴴ,ha,Matrix.one_mul]

end Iso

end QuantumSwitch.Accuracy.Optimal.Precision
