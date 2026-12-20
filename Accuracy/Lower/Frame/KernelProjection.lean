import Accuracy.Lower.Frame.Coercive

/-!
# Orthogonal projection onto the kernel of the active array

The trace is the number of columns minus the number of active rows.
We keep the inverse endpoint factor explicit, since it also occurs
in the integration-by-parts formula.
-/

noncomputable section
namespace QuantumSwitch.Accuracy.Lower.Frame

open Matrix QIT
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator ComplexConjugate

variable {U V : Type} [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V]

def LowerRows (X : Matrix U V ℂ) : Prop :=
  ∀ v, (1/256:ℝ)^2 * weight v ≤ weight (Xᴴ *ᵥ v)

def FullRows (X : Matrix U V ℂ) : Prop := IsUnit (X * Xᴴ).det

def rightInverse (X : Matrix U V ℂ) : Matrix V U ℂ :=
  Xᴴ * (X * Xᴴ)⁻¹

def nullProjector (X : Matrix U V ℂ) : CMatrix V :=
  1 - rightInverse X * X

variable {X : Matrix U V ℂ}

omit [DecidableEq V] in
theorem LowerRows.full (h : LowerRows X) : FullRows X := by
  have hp := gram_positive (M := Xᴴ) (by norm_num : 0 < (1/256:ℝ)^2) h
  rw [Matrix.conjTranspose_conjTranspose] at hp
  exact (Matrix.isUnit_iff_isUnit_det _).mp hp.isUnit

omit [DecidableEq V] in
theorem FullRows.cancel (h : FullRows X) : X * rightInverse X = 1 := by
  rw [rightInverse, ← Matrix.mul_assoc,Matrix.mul_nonsing_inv _ h]

theorem FullRows.horizontal (h : FullRows X) : X * nullProjector X = 0 := by
  rw [nullProjector, Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc,h.cancel,
    Matrix.one_mul,sub_self]

theorem projector_hermitian (X : Matrix U V ℂ) : (nullProjector X)ᴴ = nullProjector X := by
  have he : (X * Xᴴ).IsHermitian := by
    rw [Matrix.IsHermitian,Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose]
  simp only [nullProjector,rightInverse,Matrix.conjTranspose_sub,Matrix.conjTranspose_one,
    Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,he.inv.eq,Matrix.mul_assoc]

theorem FullRows.adjoint_horizontal (h : FullRows X) : nullProjector X * Xᴴ = 0 := by
  simpa only [Matrix.conjTranspose_mul,Matrix.conjTranspose_zero,projector_hermitian] using
    congrArg Matrix.conjTranspose h.horizontal

theorem FullRows.projector_sq (h : FullRows X) :
    nullProjector X * nullProjector X = nullProjector X := by
  conv => lhs; lhs; rw [nullProjector]
  rw [Matrix.sub_mul, Matrix.one_mul,Matrix.mul_assoc,h.horizontal,Matrix.mul_zero,sub_zero]

theorem FullRows.bound (h : FullRows X) : Bound 1 (nullProjector X) :=
  Bound.projection _ (projector_hermitian _) h.projector_sq

theorem FullRows.trace (h : FullRows X) :
    (nullProjector X).trace = (Fintype.card V : ℂ) - Fintype.card U := by
  rw [nullProjector,Matrix.trace_sub,Matrix.trace_mul_comm,h.cancel,Matrix.trace_one,
    Matrix.trace_one]

omit [DecidableEq V] in
theorem LowerRows.inverse_bound (h : LowerRows X) : Bound ((256:ℝ)^2) (rightInverse X) := by
  intro v
  let y := (X * Xᴴ)⁻¹ *ᵥ v
  have hy : (X * Xᴴ) *ᵥ y = v := by
    unfold y
    rw [Matrix.mulVec_mulVec,Matrix.mul_nonsing_inv _ h.full,
      Matrix.one_mulVec]
  have he : (weight (Xᴴ *ᵥ y) : ℂ) = overlap y v := by
    rw [← gram_energy,Matrix.conjTranspose_conjTranspose,hy]
  have ha := overlap_sq y v
  rw [← he,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (weight_nonneg _)] at ha
  have hb : weight y ≤ 256^2 * weight (Xᴴ *ᵥ y) := by linarith only [h y]
  rw [rightInverse,← Matrix.mulVec_mulVec]
  change weight (Xᴴ *ᵥ y) ≤ _
  rcases (weight_nonneg (Xᴴ *ᵥ y)).eq_or_lt with h₀|h₀
  · rw [← h₀]
    exact mul_nonneg (by norm_num) (weight_nonneg _)
  · apply (mul_le_mul_iff_right₀ h₀).mp
    have hc := ha.trans (mul_le_mul_of_nonneg_right hb (weight_nonneg _))
    linarith only [hc]

end QuantumSwitch.Accuracy.Lower.Frame
