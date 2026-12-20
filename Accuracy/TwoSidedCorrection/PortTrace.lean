import Accuracy.TwoSidedCorrection.PortComponent

/-!
# Traces of the joint Bell blocks

For each pair of adjacent Young diagrams the trace calculation reduces to
the last vacancy. All other vacancies give identical terms, since their
order changes only by a unitary permutation.
-/

namespace QuantumSwitch.Accuracy.TwoSided.Ports

open Matrix Equiv Young Young.Bell Finset
open scoped Kronecker ComplexOrder

noncomputable section

variable {T : Type} [Fintype T] [DecidableEq T] {n : ℕ}

theorem piece_gram (s : Fin (n+1)) (μ ν : YoungDiagram) :
    (piece T s μ ν)ᴴ * piece T s μ ν =
      schur T n μ * ((lastPort T n)ᴴ * sector T n ν * lastPort T n) * schur T n μ := by
  rw [piece_last, conjTranspose_mul, onPorts_unitary, Matrix.mul_assoc,
    ← Matrix.mul_assoc (onPorts T (n+1) (order s)⁻¹), ← map_mul, inv_mul_cancel, map_one,
    Matrix.one_mul, conjTranspose_mul, conjTranspose_mul, sector_adj, schur_adjoint]
  have h (A : Matrix (T × Words (n+1) T) (Words n T) ℂ) :
      sector T n ν * (sector T n ν * A) = sector T n ν * A := by
    rw [← Matrix.mul_assoc, sector_square]
  simp only [Matrix.mul_assoc, h]

theorem weight_trace (μ ν : YoungDiagram) :
    (weight T n μ ν).trace = (n + 1 : ℂ) *
      (((lastPort T n)ᴴ * sector T n ν * lastPort T n) * schur T n μ).trace := by
  have h (s : Fin (n+1)) : (piece T s μ ν * (piece T s μ ν)ᴴ).trace =
      (((lastPort T n)ᴴ * sector T n ν * lastPort T n) * schur T n μ).trace := by
    rw [Matrix.trace_mul_comm, piece_gram, Matrix.trace_mul_cycle, schur_square,
      Matrix.trace_mul_comm]
  rw [weight_sum, Matrix.trace_sum]
  simp only [h, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]

theorem weight_trace_ratio {μ ν : YoungDiagram} {c : ℂ}
    (hc : ((lastPort T n)ᴴ * sector T n ν * lastPort T n) * schur T n μ =
      c • schur T n μ) :
    (weight T n μ ν).trace = (n + 1 : ℂ) * c * (schur T n μ).trace := by
  rw [weight_trace, hc, Matrix.trace_smul, smul_eq_mul, mul_assoc]

def image (T : Type) [Fintype T] [DecidableEq T] (n : ℕ) (μ ν : YoungDiagram) :=
  (eigenvalue (Fintype.card T) μ ν)⁻¹ • weight T n μ ν

theorem eigenvalue_real (d : ℕ) (μ ν : YoungDiagram) :
    star (eigenvalue d μ ν) = eigenvalue d μ ν := by
  simp [eigenvalue]

theorem image_adj (μ ν : YoungDiagram) : (image T n μ ν)ᴴ = image T n μ ν := by
  rw [image, conjTranspose_smul, star_inv₀, eigenvalue_real, (weight_psd _ _).isHermitian.eq]

theorem image_square [Nonempty T] (μ ν : YoungDiagram) :
    image T n μ ν * image T n μ ν = image T n μ ν := by
  by_cases h : eigenvalue (Fintype.card T) μ ν = 0
  · simp [image, h]
  rw [image, Matrix.mul_smul, Matrix.smul_mul, weight_idempotence, smul_smul,
    smul_smul, mul_assoc, inv_mul_cancel₀ h, mul_one]

theorem image_orthogonal [Nonempty T] {μ ν μ' ν' : YoungDiagram} (h : μ ≠ μ' ∨ ν ≠ ν') :
    image T n μ ν * image T n μ' ν' = 0 := by
  rw [image, image, Matrix.mul_smul, Matrix.smul_mul, weight_orthogonal h, smul_zero, smul_zero]

theorem image_sector (μ ν : YoungDiagram) :
    sector T n ν * image T n μ ν = image T n μ ν := by
  rw [image, Matrix.mul_smul, weight, ← Matrix.mul_assoc, sector_square]

theorem image_trace (μ ν : YoungDiagram) :
    (image T n μ ν).trace = (weight T n μ ν).trace / eigenvalue (Fintype.card T) μ ν := by
  rw [image, Matrix.trace_smul, smul_eq_mul, div_eq_inv_mul]

end

end QuantumSwitch.Accuracy.TwoSided.Ports
