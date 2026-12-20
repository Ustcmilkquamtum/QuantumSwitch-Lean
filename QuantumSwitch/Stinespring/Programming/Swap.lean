import QuantumSwitch.Channels.WireMaps

/-!
# The swap and the four partial traces

The first system is the evolving register, and the second is one program
sample. The two cross terms are kept in order to exhibit the commutator.
-/

namespace QuantumSwitch.DME

open QIT Matrix Wires

noncomputable section

variable {H : Type} [Fintype H] [DecidableEq H]

/-- Exchange the data and sample registers. -/
def swap (H : Type) [Fintype H] [DecidableEq H] : CMatrix (H × H) :=
  (ReferenceIsometry.ofEquiv (Equiv.prodComm H H)).matrix

theorem swap_selfAdjoint : (swap H)ᴴ = swap H := by
  ext ⟨x,i⟩ ⟨y,j⟩
  simp [swap, Matrix.conjTranspose_apply, ReferenceIsometry.ofEquiv_matrix_apply,
    and_comm, eq_comm]

theorem swap_involution : swap H * swap H = 1 := by
  have h : (swap H)ᴴ * swap H = 1 := (ReferenceIsometry.ofEquiv (Equiv.prodComm H H)).isometry
  rwa [swap_selfAdjoint] at h

theorem swap_left (X : CMatrix (H × H)) (x i y j : H) :
    (swap H * X) (x,i) (y,j) = X (i,x) (y,j) :=
  rewire_mul_apply (Equiv.prodComm H H) X (x,i) (y,j)

theorem swap_right (X : CMatrix (H × H)) (x i y j : H) :
    (X * swap H) (x,i) (y,j) = X (x,i) (j,y) := by
  have h := congrArg star (swap_left Xᴴ y j x i)
  change (swap H * Xᴴ)ᴴ (x,i) (y,j) = Xᴴᴴ (x,i) (j,y) at h
  rwa [Matrix.conjTranspose_mul, swap_selfAdjoint, Matrix.conjTranspose_conjTranspose] at h

omit [DecidableEq H] in
theorem no_swap_trace (X Y : CMatrix H) :
    partialTraceB (Matrix.kronecker X Y) = Y.trace • X := by
  ext x y
  simp [partialTraceB, Matrix.kronecker, Matrix.trace, Finset.mul_sum, mul_comm]

theorem left_swap_trace (X Y : CMatrix H) :
    partialTraceB (swap H * Matrix.kronecker X Y) = Y * X := by
  ext x y
  simp [partialTraceB, swap_left, Matrix.kronecker, Matrix.mul_apply (M := Y), mul_comm]

theorem right_swap_trace (X Y : CMatrix H) :
    partialTraceB (Matrix.kronecker X Y * swap H) = X * Y := by
  ext x y
  simp [partialTraceB, swap_right, Matrix.kronecker, Matrix.mul_apply (M := X)]

theorem both_swap_trace (X Y : CMatrix H) :
    partialTraceB (swap H * Matrix.kronecker X Y * swap H) = X.trace • Y := by
  ext x y
  simp [partialTraceB, swap_right, swap_left, Matrix.kronecker, Matrix.trace, Finset.sum_mul]

end

end QuantumSwitch.DME
