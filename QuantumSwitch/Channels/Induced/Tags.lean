import QuantumSwitch.Channels.Induced.Hermitian
import QIT.States.TraceNorm.BlockMatrix

/-!
# Hermitian dilation of a general complex input

The two direct summands belong to the reference. They do not require
enlarging the input port on which the original channels act.
-/

open QIT Matrix
open scoped MatrixOrder ComplexOrder
noncomputable section
namespace QuantumSwitch.Induced

open Circuit

variable {X Y R : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
  [Fintype R] [DecidableEq R] {ε : ℝ}

def off (M : CMatrix X) : CMatrix (X ⊕ X) :=
  Matrix.fromBlocks 0 M Mᴴ 0

def tagged (M : CMatrix (X × R)) : CMatrix (X × (R ⊕ R)) :=
  (off M).submatrix (Equiv.prodSumDistrib X R R) (Equiv.prodSumDistrib X R R)

omit [Fintype X] [DecidableEq X] in
theorem off_hermitian (M : CMatrix X) : (off M).IsHermitian := by
  change (off M)ᴴ = _
  simp [off,Matrix.fromBlocks_conjTranspose]

omit [Fintype X] [DecidableEq X] [Fintype R] [DecidableEq R] in
theorem tagged_hermitian (M : CMatrix (X × R)) : (tagged M).IsHermitian :=
  (off_hermitian M).submatrix _

theorem off_norm (M : CMatrix X) : traceNorm (off M) = 2 * traceNorm M := by
  have h : traceNorm (off M) = traceNorm (Matrix.fromBlocks Mᴴ 0 0 M) := by
    apply traceNorm_eq_of_conjTranspose_mul_eq
    simp [off,Matrix.fromBlocks_conjTranspose,Matrix.fromBlocks_multiply]
  rw [h,Matrix.traceNorm_fromBlocks_diagonal,traceNorm_conjTranspose,two_mul]

theorem tagged_norm (M : CMatrix (X × R)) : traceNorm (tagged M) = 2 * traceNorm M := by
  rw [tagged,traceNorm_submatrix_equiv,off_norm]

theorem tagged_map {L : MatrixMap X Y} (h : ∀ M, L Mᴴ = (L M)ᴴ)
    (M : CMatrix (X × R)) :
    extend (R ⊕ R) L (tagged M) = tagged (extend R L M) := by
  ext ⟨x,i⟩ ⟨y,j⟩
  rw [extend_apply]
  rcases i with i|i <;> rcases j with j|j
  · change L 0 x y = 0
    rw [map_zero]
    rfl
  · exact (extend_apply L M (x,i) (y,j)).symm
  · change L (cut M j i)ᴴ x y = star (extend R L M (y,j) (x,i))
    rw [h,Matrix.conjTranspose_apply,extend_apply]
  · change L 0 x y = 0
    rw [map_zero]
    rfl

theorem on_matrix {Φ Ψ : Channel X Y} (h : CompleteBound Φ Ψ ε) (M : CMatrix (X × R)) :
    traceNorm (extend R (Φ.map - Ψ.map) M) ≤ 2 * ε * traceNorm M := by
  have he := on_hermitian (amplified_states h) (tagged_hermitian M)
  rw [tagged_map (diff_adjoint Φ Ψ),tagged_norm,tagged_norm] at he
  linarith only [he]

end QuantumSwitch.Induced
