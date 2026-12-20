import Accuracy.TwoSidedCorrection.Controlled
import QIT.States.Purification.ReferenceIsometry

/-!
# A circuit arm with two unconditional parallel queries

The three known isometries are independent of both queried maps. Input
and output wires for the second block may have different dimensions.
-/

namespace QuantumSwitch.Accuracy.TwoSided.Routing

open Matrix QIT
open scoped Kronecker

noncomputable section

structure Arm (X Y Q Z O M N : Type)
    [Fintype X] [Fintype Y] [Fintype Q] [Fintype Z] [Fintype O] [Fintype M] [Fintype N]
    [DecidableEq X] [DecidableEq Y] [DecidableEq Q] [DecidableEq Z] [DecidableEq O]
    [DecidableEq M] [DecidableEq N] where
  before : ReferenceIsometry X (Q × M)
  between : ReferenceIsometry (Q × M) (Z × N)
  after : ReferenceIsometry (O × N) Y

namespace Arm

variable {X Y Q Z O M N A B : Type}
    [Fintype X] [Fintype Y] [Fintype Q] [Fintype Z] [Fintype O] [Fintype M] [Fintype N]
    [Fintype A] [Fintype B]
    [DecidableEq X] [DecidableEq Y] [DecidableEq Q] [DecidableEq Z] [DecidableEq O]
    [DecidableEq M] [DecidableEq N] [DecidableEq A] [DecidableEq B]

def fill (a : Arm X Y Q Z O M N) (K : Matrix Q Q ℂ) (D : Matrix O Z ℂ) :=
  a.after.matrix * (D ⊗ₖ (1 : Matrix N N ℂ)) * a.between.matrix *
    (K ⊗ₖ (1 : Matrix M M ℂ)) * a.before.matrix

def framed (P : ReferenceIsometry X A) (F : ReferenceIsometry B Y)
    (a : (Q × M) ≃ A) (b : (Z × N) ≃ A) (c : (O × N) ≃ B) :
    Arm X Y Q Z O M N where
  before := ⟨P.matrix.submatrix a id, by
    rw [conjTranspose_submatrix, Matrix.submatrix_mul_equiv, P.isometry, Matrix.submatrix_id_id]⟩
  between := ⟨(1 : Matrix A A ℂ).submatrix b a, by
    rw [conjTranspose_submatrix, Matrix.submatrix_mul_equiv, conjTranspose_one,
      Matrix.one_mul, Matrix.submatrix_one_equiv]⟩
  after := ⟨F.matrix.submatrix id c, by
    rw [conjTranspose_submatrix, ← Matrix.submatrix_mul _ _ _ _ _ Function.bijective_id,
      F.isometry, Matrix.submatrix_one_equiv]⟩

theorem fill_framed (P : ReferenceIsometry X A) (F : ReferenceIsometry B Y)
    (a : (Q × M) ≃ A) (b : (Z × N) ≃ A) (c : (O × N) ≃ B) (K : Matrix Q Q ℂ) (D : Matrix O Z ℂ) :
    (framed P F a b c).fill K D =
      F.matrix * (D ⊗ₖ (1 : Matrix N N ℂ)).submatrix c.symm b.symm *
        (K ⊗ₖ (1 : Matrix M M ℂ)).submatrix a.symm a.symm * P.matrix := by
  have h₁ (W : Matrix (O × N) (Z × N) ℂ) :
      F.matrix.submatrix id c * W * (1 : Matrix A A ℂ).submatrix b a =
      (F.matrix * W.submatrix c.symm b.symm).submatrix id a := by
    rw [← Matrix.mul_one (F.matrix * W.submatrix c.symm b.symm),
      ← Matrix.submatrix_mul_equiv _ _ _ b, ← Matrix.submatrix_mul_equiv _ _ _ c]
    simp
  have h₂ (W : Matrix (Q × M) (Q × M) ℂ) :
      W * P.matrix.submatrix a id = (W.submatrix a.symm a.symm * P.matrix).submatrix a id := by
    rw [← Matrix.submatrix_mul_equiv _ _ _ a]
    simp
  unfold fill
  dsimp only [framed]
  rw [h₁, Matrix.mul_assoc _ _ (P.matrix.submatrix a id), h₂, Matrix.submatrix_mul_equiv,
    Matrix.submatrix_id_id]
  simp only [Matrix.mul_assoc]

end Arm

end

end QuantumSwitch.Accuracy.TwoSided.Routing
