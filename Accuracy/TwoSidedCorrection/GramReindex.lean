import Accuracy.TwoSidedCorrection.CutoffGram

/-!
# Changing register order under a compressed Gram matrix
-/

namespace QuantumSwitch.Accuracy.TwoSided

open Matrix
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {α β γ δ : Type*} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]
    [DecidableEq α] [DecidableEq β] [DecidableEq γ] [DecidableEq δ]

omit [Fintype δ] [DecidableEq β] [DecidableEq δ] in
theorem squarePrep_right (A : Matrix α α ℂ) (K : Matrix α β ℂ) (U : Matrix β δ ℂ) :
    Uᴴ * squarePrep A K * U = squarePrep A (K * U) := by
  simp only [squarePrep, conjTranspose_mul, Matrix.mul_assoc]

omit [Fintype γ] [DecidableEq γ] in
theorem squarePrep_reindex (e : β ≃ α) (A : Matrix α α ℂ) (K : Matrix α γ ℂ) :
    squarePrep (A.submatrix e e) (K.submatrix e id) = squarePrep A K := by
  have h : 1 + A.submatrix e e = (1 + A).submatrix e e := by
    rw [Matrix.submatrix_add]
    change 1 + _ = (1 : Matrix α α ℂ).submatrix e e + _
    rw [Matrix.submatrix_one_equiv]
  rw [squarePrep, h, conjTranspose_submatrix, Matrix.submatrix_mul_equiv,
    Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv, Matrix.submatrix_id_id]
  rfl

omit [DecidableEq α] [DecidableEq β] [DecidableEq γ] [Fintype γ] in
theorem compression_reindex (e : β ≃ α) (A : Matrix α α ℂ) (K : Matrix β γ ℂ) :
    (K.submatrix e.symm id)ᴴ * A * K.submatrix e.symm id = Kᴴ * A.submatrix e e * K := by
  have h : (A.submatrix e e).submatrix e.symm e.symm = A := by
    ext i j
    simp
  have hf := Matrix.submatrix_mul_equiv Kᴴ (A.submatrix e e) id e.symm e.symm
  rw [h] at hf
  rw [conjTranspose_submatrix, hf, Matrix.submatrix_mul_equiv, Matrix.submatrix_id_id]

end

end QuantumSwitch.Accuracy.TwoSided
