import Accuracy.Optimal.Moments.ReverseWeight

/-! # Cancellation of the two opposite weights in a matrix coefficient -/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Moments

open QIT Matrix Shared Lower Lower.Frame Gaussian
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Kronecker ComplexConjugate

open MeasureTheory
set_option synthInstance.maxSize 1024

variable {k n q m : ℕ} [NeZero k] {X Y Z : Register} {L : Layers}
  {a : L.Rows (Data k)} {u : Axes k} {ℓ A r : ℝ}

omit [NeZero k] in
theorem Axes.shade_pair (u : Axes k) (c e : Bit) (s : ℝ) :
    Commute ((1 : CMatrix (L.Space (Data k))) ⊗ₖ u.shade n s) ((mix u L n).paired c e) := by
  have h (b : Bool) (i j : Data k) :
      Commute ((1 : CMatrix (L.Space (Data k))) ⊗ₖ u.shade n s)
        (((mix u L n).side b).unit i j) :=
    ((mix u L n).side b).intertwine (S := (mix u L n).side b) _
      (fun g => (u.shade_intertwine L n s b g).eq) _
  unfold Couple.paired Commute SemiconjBy
  rw [Matrix.mul_sum,Matrix.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.mul_sum,Matrix.sum_mul]
  exact Finset.sum_congr rfl fun j _ => ((h false _ _).mul_right (h true _ _)).eq

def shift (u : Axes k) (L : Layers) (n : ℕ) (X : Register) (s : ℝ) :=
  liftOp X ((1 : CMatrix (L.Space (Data k))) ⊗ₖ u.shade n s)

omit [NeZero k] in
theorem shift_cancel (u : Axes k) (s : ℝ) :
    (shift u L n X s)ᴴ * shift u L n X (-s) = 1 := by
  rw [shift,shift,lift_adj,Matrix.conjTranspose_kronecker,Matrix.conjTranspose_one,
    Axes.shade_adj,← lift_mul,← Matrix.mul_kronecker_mul,Matrix.one_mul,Axes.shade_add,
    add_neg_cancel,Axes.shade_zero,Matrix.one_kronecker_one,lift_one]

omit [NeZero k] in
theorem shift_comm (u : Axes k) (s : ℝ) (c e : Bit) (z : ℂ) :
    Commute (shift u L n X s) (liftOp X ((mix u L n).balanced c e z)) := by
  unfold Commute SemiconjBy shift
  rw [← lift_mul,← lift_mul]
  exact congrArg (liftOp X) (both_comm (u.shade_pair c e s) (u.shade_pair e c s) z).eq

theorem counter {I : Type} [Fintype I] [DecidableEq I] {B S T : CMatrix I}
    (v : I → ℂ) (hB : Bᴴ = B) (hS : Sᴴ*T = 1) (hT : Commute T B) (m : ℕ) :
    weight (B^m *ᵥ v) ≤ mag (S *ᵥ v) * mag (B^(m+m) *ᵥ T *ᵥ v) := by
  refine le_trans ?_ (mag_overlap _ _)
  rw [Matrix.mulVec_mulVec,← (hT.pow_right _).eq,← Matrix.mulVec_mulVec,adjoint_pair,
    Matrix.mulVec_mulVec]
  rw [show Tᴴ * S = 1 by simpa using congrArg Matrix.conjTranspose hS,Matrix.one_mulVec]
  rw [← even_energy hB,energy]
  exact Complex.re_le_norm _

end QuantumSwitch.Accuracy.Optimal.Moments
