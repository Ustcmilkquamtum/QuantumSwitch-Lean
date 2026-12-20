import QuantumSwitch.Channels.Wires
import Mathlib.LinearAlgebra.UnitaryGroup

/-!
# A reconstruction map for a finite unitary representation

The permutation-register decoder in the common-dilation construction can
be written without choosing Schur bases. For the representation U, let
F(X) be the sum of Tr(U_g† X) U_g. This map intertwines left and right
multiplication by the group algebra. Its normalizing operator F(I) is
central and will be shown strictly positive.
-/

namespace QuantumSwitch.Yoshida

open QIT Matrix

noncomputable section

variable {G H : Type} [Group G] [Fintype H] [DecidableEq H]

abbrev Rep (G H : Type) [Group G] [Fintype H] [DecidableEq H] :=
  G →* Matrix.unitaryGroup H ℂ

variable (U : Rep G H)

/-- Write the group action as a complex matrix. -/
def op (g : G) : CMatrix H := (U g).val

@[simp] theorem op_one : op U 1 = 1 := by rw [op, map_one]; rfl

theorem op_mul (g h : G) : op U (g*h) = op U g * op U h := by
  rw [op, map_mul]
  rfl

theorem op_inv (g : G) : op U g⁻¹ = (op U g)ᴴ := by
  rw [op, map_inv]
  rfl

@[simp] theorem op_adjoint_mul (g : G) : (op U g)ᴴ * op U g = 1 :=
  Matrix.mem_unitaryGroup_iff'.mp (U g).property

@[simp] theorem op_mul_adjoint (g : G) : op U g * (op U g)ᴴ = 1 :=
  Matrix.mem_unitaryGroup_iff.mp (U g).property

theorem op_mixed (g h : G) : op U (g*h⁻¹) = op U g * (op U h)ᴴ := by
  rw [op_mul, op_inv]

variable [Fintype G]

/-- The operator frame map. No linear independence is assumed. -/
def frame : MatrixMap H H where
  toFun X := ∑ g, ((op U g)ᴴ * X).trace • op U g
  map_add' X Y := by simp [Matrix.mul_add, add_smul, Finset.sum_add_distrib]
  map_smul' z X := by simp [Finset.smul_sum, smul_smul]

theorem frame_apply (X : CMatrix H) :
    frame U X = ∑ g, ((op U g)ᴴ * X).trace • op U g := rfl

theorem frame_left (g : G) (X : CMatrix H) :
    frame U (op U g * X) = op U g * frame U X := by
  rw [frame_apply, frame_apply, Matrix.mul_sum]
  symm
  refine Fintype.sum_equiv (Equiv.mulLeft g) _ _ fun h => ?_
  rw [show (Equiv.mulLeft g) h = g*h from rfl, op_mul, Matrix.conjTranspose_mul,
    Matrix.mul_assoc, ← Matrix.mul_assoc (op U g)ᴴ, op_adjoint_mul,
    Matrix.one_mul, Matrix.mul_smul]

theorem frame_right (X : CMatrix H) (g : G) :
    frame U (X * op U g) = frame U X * op U g := by
  rw [frame_apply, frame_apply, Matrix.sum_mul]
  symm
  refine Fintype.sum_equiv (Equiv.mulRight g) _ _ fun h => ?_
  have ht : (((op U g)ᴴ * (op U h)ᴴ) * (X * op U g)).trace =
      ((op U h)ᴴ * X).trace := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc (op U h)ᴴ, Matrix.trace_mul_comm,
      Matrix.mul_assoc, op_mul_adjoint, Matrix.mul_one]
  rw [show (Equiv.mulRight g) h = h*g from rfl, op_mul, Matrix.conjTranspose_mul, ht, Matrix.smul_mul]

/-- F is self-adjoint for the bilinear trace pairing. -/
theorem trace_frame (X Y : CMatrix H) :
    (frame U X * Y).trace = (X * frame U Y).trace := by
  rw [frame_apply, frame_apply, Matrix.sum_mul, Matrix.mul_sum, Matrix.trace_sum,
    Matrix.trace_sum]
  refine Fintype.sum_equiv (Equiv.inv G) _ _ fun g => ?_
  simp only [Equiv.inv_apply, op_inv, Matrix.conjTranspose_conjTranspose,
    Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
  rw [Matrix.trace_mul_comm X, mul_comm]

/-- The normalization is a matrix on the original environment. -/
def center : CMatrix H := frame U 1

theorem frame_op (g : G) : frame U (op U g) = op U g * center U := by
  simpa only [center, Matrix.mul_one] using frame_left U g 1

theorem center_comm (g : G) : center U * op U g = op U g * center U := by
  change frame U 1 * op U g = _
  rw [← frame_right, Matrix.one_mul, frame_op]

theorem frame_center_left (X : CMatrix H) :
    frame U (center U * X) = center U * frame U X := by
  rw [center, frame_apply U 1, Matrix.sum_mul, map_sum, Matrix.sum_mul]
  simp only [Matrix.smul_mul, map_smul, frame_left]

/-- The group algebra is the subspace spanned by the representation. -/
def algebra : Submodule ℂ (CMatrix H) := Submodule.span ℂ (Set.range (op U))

theorem frame_on_algebra {X : CMatrix H} (h : X ∈ algebra U) :
    frame U X = X * center U := by
  induction h using Submodule.span_induction with
  | mem Y hY =>
    obtain ⟨g,rfl⟩ := hY
    exact frame_op U g
  | zero => simp
  | add X Y _ _ hX hY => rw [map_add, Matrix.add_mul, hX, hY]
  | smul a X _ hX => rw [map_smul, Matrix.smul_mul, hX]

end

end QuantumSwitch.Yoshida
