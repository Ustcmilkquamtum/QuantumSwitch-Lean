import Accuracy.Optimal.Precision.Reference
import Accuracy.Optimal.Precision.RecordChain

/-!
# Pulling a weighted operation through an isometry
-/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Precision

open QIT Matrix Lower Lower.Frame
open scoped ComplexConjugate Matrix.Norms.L2Operator

variable {k K : ℕ}
open scoped MatrixOrder ComplexOrder Kronecker

namespace Iso

variable {X Y Z U V : Type} [Fintype X] [Fintype Y] [Fintype Z]
    [Fintype U] [Fintype V]

def back (D : Matrix Y X ℂ) (A : CMatrix Y) : CMatrix X := Dᴴ * A * D

theorem back_mono (D : Matrix Y X ℂ) {A B : CMatrix Y} (h : A ≤ B) :
    back D A ≤ back D B := by
  rw [Matrix.le_iff,back,back,← Matrix.sub_mul,← Matrix.mul_sub]
  exact (Matrix.le_iff.mp h).conjTranspose_mul_mul_same _

omit [Fintype X] in
theorem back_one [DecidableEq X] [DecidableEq Y] {D : Matrix Y X ℂ}
    (hd : Dᴴ * D = 1) : back D 1 = 1 := by
  rw [back,Matrix.mul_one,hd]

omit [Fintype X] in
theorem back_comp (D : Matrix Y X ℂ) (F : Matrix Z Y ℂ) (A : CMatrix Z) :
    back (F * D) A = back D (back F A) := by
  simp only [back,Matrix.conjTranspose_mul,Matrix.mul_assoc]

omit [Fintype X] [Fintype U] in
theorem back_kronecker (D : Matrix Y X ℂ) (F : Matrix V U ℂ)
    (A : CMatrix Y) (B : CMatrix V) :
    back (D ⊗ₖ F) (A ⊗ₖ B) = back D A ⊗ₖ back F B := by
  rw [back,Matrix.conjTranspose_kronecker,← Matrix.mul_kronecker_mul,
    ← Matrix.mul_kronecker_mul,back,back]

omit [Fintype U] [Fintype X] in
theorem back_perm (D : Matrix Y X ℂ) (A : CMatrix Y) (e : V ≃ Y) (f : U ≃ X) :
    back (perm D e f) (perm A e e) = perm (back D A) f f := by
  have h : (perm D e f)ᴴ = perm Dᴴ f e := rfl
  rw [back,h,perm_mul,perm_mul,back]

omit [Fintype U] [Fintype X] in
theorem perm_mono (e : U ≃ X) {A B : CMatrix X} (h : A ≤ B) :
    perm A e e ≤ perm B e e :=
  (Matrix.le_iff.mp h).submatrix e

theorem left_mono {A : CMatrix X} {B C : CMatrix Y} (ha : 0 ≤ A) (h : B ≤ C) :
    A ⊗ₖ B ≤ A ⊗ₖ C := by
  rw [Matrix.le_iff]
  have hh : A ⊗ₖ C - A ⊗ₖ B = A ⊗ₖ (C - B) := by
    ext x y
    simp [mul_sub]
  rw [hh]
  exact (Matrix.nonneg_iff_posSemidef.mp ha).kronecker (Matrix.le_iff.mp h)

theorem right_mono {A B : CMatrix X} {C : CMatrix Y} (h : A ≤ B) (hc : 0 ≤ C) :
    A ⊗ₖ C ≤ B ⊗ₖ C := by
  rw [Matrix.le_iff]
  have hh : B ⊗ₖ C - A ⊗ₖ C = (B - A) ⊗ₖ C := by
    ext x y
    simp [sub_mul]
  rw [hh]
  exact (Matrix.le_iff.mp h).kronecker (Matrix.nonneg_iff_posSemidef.mp hc)

theorem extra_lower [DecidableEq X] [DecidableEq Y] {A : CMatrix Y} (h : 1 ≤ A) :
    1 ≤ (1 : CMatrix X) ⊗ₖ A := by
  rw [← Matrix.one_kronecker_one]
  exact left_mono zero_le_one h

end Iso

end QuantumSwitch.Accuracy.Optimal.Precision
