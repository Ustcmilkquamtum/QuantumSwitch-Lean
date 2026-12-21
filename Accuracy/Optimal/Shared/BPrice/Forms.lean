import Accuracy.Optimal.Shared.BPrice.Filter

/-! # Linearity of the real block and two-coordinate energy tests -/

open Matrix QIT Function
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Kronecker ComplexConjugate
noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Shared.BPrice
open Lower Lower.Frame Moments Precision

set_option synthInstance.maxSize 32768
set_option maxHeartbeats 110000

variable {k K q R : ℕ}

variable {X I : Type} [Fintype X]

theorem testLine_add (L M : Fin k → Fin k → CMatrix X) (v : Fin k → X → ℂ) :
    testLine (fun i j => L i j + M i j) v = testLine L v + testLine M v := by
  simp only [testLine,Matrix.add_mulVec,overlap_add_right,Complex.add_re,Finset.sum_add_distrib]

theorem testLine_scale (a : ℝ) (L : Fin k → Fin k → CMatrix X) (v : Fin k → X → ℂ) :
    testLine (fun i j => a • L i j) v = a * testLine L v := by
  have h (M : CMatrix X) : a • M = (a:ℂ) • M := by ext; simp
  simp only [testLine,h,Matrix.smul_mulVec,overlap_smul_right,
    Complex.re_ofReal_mul,Finset.mul_sum]

theorem grid_scale (r : ℝ) (M : Pair k → Pair k → CMatrix X) (f : Pair k → X → ℂ) :
    grid (fun p t => r • M p t) f = r * grid M f := by
  have h (A : CMatrix X) : r • A = (r:ℂ) • A := by ext; simp
  simp only [grid,h,Matrix.smul_mulVec,overlap_smul_right,Complex.re_ofReal_mul,
    Finset.mul_sum]

theorem grid_add (M N : Pair k → Pair k → CMatrix X) (f : Pair k → X → ℂ) :
    grid (fun p t => M p t + N p t) f = grid M f + grid N f := by
  simp only [grid,Matrix.add_mulVec,overlap_add_right,Complex.add_re,Finset.sum_add_distrib]

theorem grid_sum (D : Finset I) (M : I → Pair k → Pair k → CMatrix X)
    (f : Pair k → X → ℂ) :
    grid (fun p t => ∑ i ∈ D, M i p t) f = ∑ i ∈ D, grid (M i) f := by
  simp only [grid,Matrix.sum_mulVec,overlap_sum_right,Complex.re_sum]
  conv => rhs; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

end QuantumSwitch.Accuracy.Optimal.Shared.BPrice
