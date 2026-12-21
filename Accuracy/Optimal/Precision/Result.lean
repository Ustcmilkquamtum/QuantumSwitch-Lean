import Accuracy.Optimal.Precision.FromPhysical
import Accuracy.Optimal.Precision.PhysicalResult

/-! # Draft 3, the large-load experiment -/

namespace QuantumSwitch.Accuracy.Optimal.Precision

theorem estimate : PrecisionEstimate :=
  of_physical_costs (fun K _ B => physical_costs K B)

end QuantumSwitch.Accuracy.Optimal.Precision
