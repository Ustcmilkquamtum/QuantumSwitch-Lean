import Accuracy.Optimal.Shared.BPrice.Split
import Accuracy.Optimal.Shared.BPrice.Rough

/-! # Coincident-site estimates for the incoming X register and the reference row -/

open Matrix QIT
noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Shared
open Lower Lower.Frame Precision

set_option synthInstance.maxSize 32768
set_option maxHeartbeats 800000

theorem coincident_price : Precision.CoincidentPrice := by
  refine ⟨144,by norm_num,?_⟩
  intro k K q R inst inst' S C a
  constructor
  · intro F e s v hv
    apply (BPrice.incoming S C a e s F v hv).trans
    apply mul_le_mul_of_nonneg_right (by norm_num)
    rw [Setting.panel_B]
    exact S.panel_nonneg C a s false 0 v
  · intro c e s _
    exact BPrice.rough S C a c e s

end QuantumSwitch.Accuracy.Optimal.Shared
