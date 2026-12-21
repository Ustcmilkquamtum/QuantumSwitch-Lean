import Accuracy.Optimal.Moments.Energy

/-! # The output sum is invariant under a change of orthonormal basis -/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Outcome

open MeasureTheory
open QIT Matrix
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Kronecker ComplexConjugate

set_option synthInstance.maxSize 2048


open Lower Lower.Frame Moments

theorem rotation {k : ℕ} {R : CMatrix (Fin k)} (h : Rᴴ * R = 1)
    {J : Type} [Fintype J] (F : Fin k → J → ℂ) :
    (∑ x, weight (∑ i, R x i • F i)) = ∑ i, weight (F i) := by
  have hr (v : Fin k → ℂ) : weight (R *ᵥ v) = weight v := by
    rw [← energy_one,energy_pull, Matrix.mul_one,h,energy_one]
  simp only [weight,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  rw [Finset.sum_comm,Finset.sum_comm (f := fun i y => ‖F i y‖^2)]
  exact Finset.sum_congr rfl fun y _ => hr (fun i => F i y)

end QuantumSwitch.Accuracy.Optimal.Outcome
