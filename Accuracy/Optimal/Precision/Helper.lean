import Accuracy.Optimal.Precision.TiltBranch
import Accuracy.Optimal.Precision.Acceptance

/-!
# A single conditional submission, with spectators
-/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Precision

open QIT Matrix Lower Lower.Frame
open scoped ComplexConjugate Matrix.Norms.L2Operator

variable {k K : ℕ}
open Shared Gaussian
open scoped MatrixOrder ComplexOrder Kronecker

namespace Iso

variable {A B I : Type} [Fintype A] [Fintype B] [Fintype I]

omit [Fintype A] in
theorem back_sum (M : Matrix B A ℂ) (D : I → CMatrix B) :
    back M (∑ i, D i) = ∑ i, back M (D i) := by
  simp only [back,Matrix.mul_sum,Matrix.sum_mul]

omit [Fintype A] [Fintype B] in
theorem left_sum (M : CMatrix A) (D : I → CMatrix B) :
    M ⊗ₖ (∑ i, D i) = ∑ i, M ⊗ₖ D i := by
  ext x y
  simp [Matrix.sum_apply,Finset.mul_sum]

omit [Fintype A] [Fintype B] in
theorem right_sum (M : I → CMatrix A) (D : CMatrix B) :
    (∑ i, M i) ⊗ₖ D = ∑ i, (M i) ⊗ₖ D := by
  ext x y
  simp [Matrix.sum_apply,Finset.sum_mul]

omit [Fintype A] in
theorem back_identity [DecidableEq B] (M : Matrix B A ℂ) :
    back M 1 = Mᴴ * M := by
  rw [back,Matrix.mul_one]

omit [Fintype A] in
theorem back_sub (M : Matrix B A ℂ) (C D : CMatrix B) :
    back M (C-D) = back M C - back M D := by
  simp only [back,Matrix.mul_sub,Matrix.sub_mul]

omit [Fintype A] in
theorem back_add (M : Matrix B A ℂ) (C D : CMatrix B) :
    back M (C+D) = back M C + back M D := by
  simp only [back,Matrix.mul_add,Matrix.add_mul]

omit [Fintype A] in
theorem back_scale (M : Matrix B A ℂ) (c : ℝ) (D : CMatrix B) :
    back M (c • D) = c • back M D := by
  simp only [back,Matrix.mul_smul,Matrix.smul_mul]

end Iso

namespace Helper

variable {X T M N : Type} [Fintype X] [Fintype T] [Fintype M]
  [DecidableEq X] [DecidableEq T] [DecidableEq M]

def before (A : Matrix (T × T) X ℂ) (M : Type) [DecidableEq M] :
    Matrix (T × (T × M)) (X × M) ℂ :=
  Iso.perm (A ⊗ₖ (1 : CMatrix M)) (Equiv.prodAssoc _ _ _).symm (Equiv.refl _)

def send (A : Matrix (T × T) X ℂ) (D : Matrix N (T × M) ℂ) : Matrix (T × N) (X × M) ℂ :=
  ((1 : CMatrix T) ⊗ₖ D) * before A M

omit [Fintype X] [DecidableEq X] in
theorem before_back (A : Matrix (T × T) X ℂ) (B : CMatrix T) (C : CMatrix M) :
    Iso.back (before A M) ((1 : CMatrix T) ⊗ₖ (B ⊗ₖ C)) =
      Iso.back A ((1 : CMatrix T) ⊗ₖ B) ⊗ₖ C := by
  have he : (1 : CMatrix T) ⊗ₖ (B ⊗ₖ C) =
      Iso.perm (((1 : CMatrix T) ⊗ₖ B) ⊗ₖ C)
        (Equiv.prodAssoc _ _ _).symm (Equiv.prodAssoc _ _ _).symm := by
    ext i j
    exact (mul_assoc _ _ _).symm
  rw [before,he,Iso.back_perm,Iso.back_kronecker]
  have hd : Iso.back 1 C = C := by simp [Iso.back]
  rw [hd]
  rfl

variable {I : Type} [Fintype I] {L : I → Register}

omit [Fintype X] [DecidableEq X] in
theorem send_back (A : Matrix (T × T) X ℂ)
    (D : (i : I) → Matrix (L i) (T × M) ℂ) (V : (i : I) → CMatrix (L i)) :
    (∑ i, Iso.back (send A (D i)) ((1 : CMatrix T) ⊗ₖ V i)) =
      Iso.back (before A M) ((1 : CMatrix T) ⊗ₖ (∑ i, Iso.back (D i) (V i))) := by
  simp only [send,Iso.back_comp,Iso.back_kronecker,
    show Iso.back (1 : CMatrix T) 1 = 1 by simp [Iso.back],Iso.left_sum,Iso.back_sum]

omit [DecidableEq X] in
theorem send_le (A : Matrix (T × T) X ℂ)
    (D : (i : I) → Matrix (L i) (T × M) ℂ) (V : (i : I) → CMatrix (L i))
    {B : CMatrix T} {C : CMatrix M}
    (h : ∑ i, Iso.back (D i) (V i) ≤ B ⊗ₖ C) :
    (∑ i, Iso.back (send A (D i)) ((1 : CMatrix T) ⊗ₖ V i)) ≤
      Iso.back A ((1 : CMatrix T) ⊗ₖ B) ⊗ₖ C := by
  rw [send_back, ← before_back]
  exact Iso.back_mono _ (Iso.left_mono zero_le_one h)

end Helper

end QuantumSwitch.Accuracy.Optimal.Precision
