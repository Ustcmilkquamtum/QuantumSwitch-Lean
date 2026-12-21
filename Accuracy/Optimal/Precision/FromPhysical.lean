import Accuracy.Optimal.Precision.Uniform
import Accuracy.Optimal.Shared.Calibration

/-! # Passing from the physical comparison to the large-load estimate -/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Precision
open QIT Matrix Lower Lower.Frame Moments MeasureTheory
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Kronecker ComplexConjugate

set_option synthInstance.maxSize 32768
set_option maxHeartbeats 800000


/-- The tag dimension and both calibration constants are fixed before
the dimension, the number of slots, or the requested tolerance. -/
theorem of_physical_costs
    (h : ∀ K : ℕ, ∀ [NeZero K], ∀ B : ℝ, PhysicalCosts K B) :
    PrecisionEstimate := by
  obtain ⟨K,hK,c,B,hc,hc',hB,hcode⟩ := Shared.calibration
  exact reduce hc hc' hB hcode (uniform_costs hc hc' hB (h K B))

end QuantumSwitch.Accuracy.Optimal.Precision
