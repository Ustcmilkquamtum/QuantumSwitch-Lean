import Accuracy.Optimal.Precision.Form

/-!
# The response derivative as a single private insertion
-/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Precision

open QIT Matrix Lower Lower.Frame
open scoped ComplexConjugate Matrix.Norms.L2Operator

variable {k K : ℕ}
open Function
open scoped Kronecker
set_option synthInstance.maxSize 32768
set_option maxHeartbeats 800000

namespace Prior
variable [NeZero k] [NeZero K] {n : ℕ} (C : Circuit k K n)
    (O : Angles k K) (F : Frames k K)

def coefficients : Table C :=
  fun d p r => conj (f C (Geometry.flat k) O F (0,0) 0 ((d.2.1,d.1),p)) *
    f C (Geometry.flat k) O F (0,0) 1 ((d.2.2,d.1),r)

theorem evaluate_coefficients (p r : Pair k) (M : Factors k K n) :
    evaluate C p r M (coefficients C O F) = read C O F p r M := by
  change (∑ d, coefficients C O F d p r * kernel M d.2.1 d.2.2) = _
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [Fintype.sum_prod_type]
  simp only [overlap,Matrix.mulVec,dotProduct,Finset.mul_sum,component,coefficients]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem measured_coefficients (G : Geometry k) (P : CMatrix (Pair k)) :
    measured C P (metric G) (coefficients C O F) =
      contract P (observed (source C G O F) F) := by
  simp only [measured,LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul,
    evaluate_coefficients, read_moments,contract]

def rawSignal (G : Geometry k) :=
  ((k : ℂ)⁻¹)^2 * ∑ p, ∑ r, ∑ s ∈ even n,
    between C (f C G O F (0,0) 0) (f C G O F (0,0) 1) p r
      (update (fun _ => 1) s (adjust G p r))

theorem detected_coefficients (G : Geometry k) :
    detected C (metric G) (coefficients C O F) = rawSignal C O F G := by
  simp only [detected,LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul,
    evaluate_coefficients,rawSignal]
  refine congrArg (((k : ℂ)⁻¹)^2 * ·) ?_
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun r _ =>
    Finset.sum_congr rfl fun s hs => ?_
  rw [read_adjust C G O F p r s (Finset.mem_filter.mp hs).2]

end Prior

end QuantumSwitch.Accuracy.Optimal.Precision
