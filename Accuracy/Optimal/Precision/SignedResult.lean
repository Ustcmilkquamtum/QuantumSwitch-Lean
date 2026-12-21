import Accuracy.Optimal.Precision.Signed.Prices
import Accuracy.Optimal.Precision.BellPrice.Result

/-! # Signed Bell estimates with an unrestricted external reference -/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Precision
open QIT Matrix Lower Lower.Frame Moments MeasureTheory
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Kronecker ComplexConjugate

set_option synthInstance.maxSize 32768
set_option maxHeartbeats 800000


theorem signed_rows {K : ℕ} [NeZero K] {c B : ℝ} (hc : 0 < c) (hc' : c ≤ 1/2) (hB : 1 ≤ B) :
    SignedRows K c B :=
  signed_rows_of_prices hc hc' hB (Double.prices hc)

end QuantumSwitch.Accuracy.Optimal.Precision
